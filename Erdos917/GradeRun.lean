import Erdos917.GradeGreedy
import Erdos917.GradeAdd
import Erdos917.ColumnOrder

/-!
# All columns at the same price
-/

namespace Erdos917.ColumnElim
open Finset Module Submodule
open scoped Classical

variable {X Y J D W : Type*}
  [AddCommGroup D] [Module ℚ D] [FiniteDimensional ℚ D]
  [AddCommGroup W] [Module ℚ W] [FiniteDimensional ℚ W]
  {l t h : ℕ} {P : Finset Y} {R S A : Y → Finset X} {a : Y → X → D}
  {u : Y → X → W} {B : Submodule ℚ W} {c : X → W}
  {L : Y → D →ₗ[ℚ] W}

/-- A single order of the columns suffices. New marked rows are
charged to all their still unexposed occurrences in the band. -/
theorem Display.run (d : Display P R A a u B c L) (sub : ∀ y, A y ⊆ R y)
    (rate : ∀ y, Rate l t (a y) (S y) (R y)) (le : t ≤ l)
    (V : Submodule ℚ W) (bv : B ≤ V) (K : Finset X)
    (known : ∀ x ∈ K, c x ∈ V)
    (past : ∀ y ∈ P, ∀ x ∈ S y, L y (a y x) ∈ V)
    (freq : Often P R A K h) :
    ∃ Z : Submodule ℚ W, V ≤ Z ∧
      (∀ y ∈ P, ∀ x ∈ R y, c x ∈ Z ∧ u y x ∈ Z) ∧
      h * l * finrank ℚ Z + h * t * K.card ≤
        h * l * finrank ℚ V + h * t * (K ∪ P.biUnion R).card +
        h * t * (∑ y ∈ P, (A y).card) + (l-t) * ∑ y ∈ P, (A y \ K).card := by
  induction P using Finset.strongInductionOn generalizing K V with
  | _ P ih =>
    by_cases n : P.Nonempty
    · obtain ⟨y, hy, pay⟩ := freq.greedy n
      obtain ⟨U, vu, mem, step⟩ := (rate y).add le (A y) K (u y) c (L y) V
        (sub y) (d.support y hy) (fun x hx => bv (d.eq y hy x hx)) known (past y hy)
      have kn : ∀ x ∈ K ∪ R y, c x ∈ U :=
        fun x hx => (mem_union.mp hx).elim (fun k => vu (known x k)) (fun r => (mem x r).1)
      obtain ⟨Z, uz, all, cost⟩ := ih _ (erase_ssubset hy)
        (d.restrict (erase_subset y P)) U (bv.trans vu) (K ∪ R y) kn
        (fun z hz x hx => vu (past z (mem_of_mem_erase hz) x hx)) (freq.erase y)
      refine ⟨Z, vu.trans uz, ?_, ?_⟩
      · intro z hz x hx
        by_cases e : z = y
        · subst z
          exact ⟨uz (mem x hx).1, uz (mem x hx).2⟩
        · exact all z (mem_erase.mpr ⟨e,hz⟩) x hx
      · have uni : (K ∪ R y) ∪ (P.erase y).biUnion R = K ∪ P.biUnion R := by
          rw [union_assoc, ← biUnion_insert, insert_erase hy]
        rw [uni] at cost
        have grow : (K ∪ R y).card = K.card + (R y \ K).card := by
          have b := card_union_add_card_inter (R y) K
          have c1 := card_sdiff_add_card_inter (R y) K
          rw [union_comm]
          omega
        rw [grow, Nat.mul_add (h*t) K.card] at cost
        have step' := Nat.mul_le_mul_left h step
        simp only [Nat.mul_add, ← Nat.mul_assoc] at step'
        have pay' := Nat.mul_le_mul_left (l-t) pay
        rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm (l-t) h] at pay'
        rw [← add_sum_erase _ (fun z => (A z).card) hy, Nat.mul_add (h*t) (A y).card]
        omega
    · rw [not_nonempty_iff_eq_empty.mp n]
      exact ⟨V, le_rfl, by simp, by simp⟩


end Erdos917.ColumnElim
