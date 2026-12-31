import Erdos917.GradeLedger
import Erdos917.GradeSample

/-!
# A separate price for each occurrence of a marked position
-/

namespace Erdos917.ColumnElim
open Finset Module Submodule
open scoped Classical

variable {X Y J D : Type*}
  [AddCommGroup D] [Module ℚ D] [FiniteDimensional ℚ D]
  [Fintype X] [Fintype Y] [Fintype J]
  {l h m : ℕ} {Q : J → Finset Y} {A : J → Y → Finset X}
  {N M : Y → Finset X} {a : Y → X → D} {C : ∀ y, Chain l (a y) (N y)}
  {F : Type*} [AddCommGroup F] [Module ℚ F] [FiniteDimensional ℚ F]
  {b : J → Y → X → F}
  {B : ℕ} {v w : Y → X → ℕ} {z : J → ℕ} {u : Y → ℕ}

omit [FiniteDimensional ℚ D] [FiniteDimensional ℚ F] in
/-- The number of positions in band i is replaced by their total price.
The higher price at an entry must be covered by the selected witness. -/
theorem toll_cover (C : ∀ y, Chain l (a y) (N y))
    (p : PrivateBound (fun j => (Q j : Set Y)) m)
    (cap : ∀ y x, v y x ≤ B)
    (cert : ∀ y, ∀ x ∈ N y, ∃ j, y ∈ Q j ∧ v y x ≤ z j ∧
      Isolate (Q j) N a (b j) y x)
    (h i : ℕ) :
    (∑ y, ∑ x ∈ bands C i y, v y x) ≤ B*(Fintype.card X * (2*h*m)) +
      ∑ j, z j * volume (Q j) (bands C i) (selectMarks C Q N b h j) := by
  let A := selectMarks C Q N b h
  let R := bands C i
  let V (j : J) := volume (Q j) R (A j)
  let T (t : ℕ) (y : Y) := window (v y) t
  let W (t : ℕ) (j : J) (y : Y) := if t < z j then A j y else ∅
  have one (t : ℕ) : volume univ R (T t) ≤ Fintype.card X * (2*h*m) +
      ∑ j, if t < z j then V j else 0 := by
    have e (j : J) : volume (Q j) R (W t j) = if t < z j then V j else 0 := by
      by_cases g : t < z j
      · simp only [W, g, if_true, V]
      · simp [W, volume, g]
    simp only [← e]
    apply band_cover p
    intro y x hx good
    obtain ⟨ht,hb⟩ := mem_inter.mp hx
    have hn : x ∈ N y := (C y).step i |>.2.1 (mem_sdiff.mp hb).1
    obtain ⟨j, yj, hv, iso⟩ := cert y x hn
    have tj : t < z j := (in_window.mp ht).trans_le hv
    refine ⟨j, yj, ?_⟩
    simp only [W,tj,if_true]
    refine mem_filter.mpr ⟨hn,iso,?_⟩
    intro k _ hk
    exact (bands_unique hb hk) ▸ good
  have tot := sum_le_sum (s := range B) fun t _ => one t
  rw [sum_add_distrib, sum_const, smul_eq_mul, card_range, sum_comm (s := range B)
    (t := univ)] at tot
  have left : (∑ t ∈ range B, volume univ R (T t)) =
      ∑ y, ∑ x ∈ bands C i y, v y x := by
    unfold volume
    rw [sum_comm]
    apply sum_congr rfl
    intro y _
    simpa only [T, inter_comm (window (v y) _), R] using windows_sum (cap y) (R y)
  rw [← left]
  refine tot.trans (Nat.add_le_add_left (sum_le_sum ?_) _)
  intro j _
  rw [← sum_filter, sum_const, smul_eq_mul]
  apply Nat.mul_le_mul_right
  have sub : ((range B).filter fun t => t < z j) ⊆ range (z j) :=
    fun _ ht => mem_range.mpr (mem_filter.mp ht).2
  exact (card_le_card sub).trans_eq (card_range _)


end Erdos917.ColumnElim
