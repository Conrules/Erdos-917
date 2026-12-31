import Erdos917.ColumnStep

/-!
# Adding columns in order and counting previously seen target rows
-/

namespace Erdos917.ColumnElim
open Finset Module Submodule
open scoped Classical

variable {X Y J D W : Type*}
  [AddCommGroup D] [Module ℚ D] [FiniteDimensional ℚ D]
  [AddCommGroup W] [Module ℚ W] [FiniteDimensional ℚ W]

/-- Target positions with another occurrence of their row at a related column. -/
noncomputable def shared (r : Y → Y → Prop) (Q : Finset Y)
    (R A : Y → Finset X) (y : Y) : Finset X :=
  (A y).filter fun x => ∃ z ∈ Q, r z y ∧ x ∈ R z

/-- The map on column y may depend on the family Q being tested.
The source vectors a y x are chosen before the family. -/
structure Display (Q : Finset Y) (R A : Y → Finset X) (a : Y → X → D)
    (u : Y → X → W) (B : Submodule ℚ W) (c : X → W)
    (L : Y → D →ₗ[ℚ] W) : Prop where
  support : ∀ y ∈ Q, ∀ x ∈ R y, x ∉ A y → u y x = 0
  eq : ∀ y ∈ Q, ∀ x ∈ R y, u y x - c x - L y (a y x) ∈ B

variable {Q : Finset Y} {R A : Y → Finset X} {a : Y → X → D}
  {u : Y → X → W} {B : Submodule ℚ W} {c : X → W}
  {L : Y → D →ₗ[ℚ] W}

omit [FiniteDimensional ℚ D] [FiniteDimensional ℚ W] in
theorem Display.restrict {S : Finset Y} (h : Display Q R A a u B c L) (sub : S ⊆ Q) :
    Display S R A a u B c L :=
  ⟨fun y hy => h.support y (sub hy), fun y hy => h.eq y (sub hy)⟩

theorem Display.ordered [LinearOrder Y] (k : ℕ)
    (tr : ∀ y, Trimmed (k+1) (a y) (R y))
    (sub : ∀ y, A y ⊆ R y) (h : Display Q R A a u B c L) :
    ∃ V : Submodule ℚ W, B ≤ V ∧
      (∀ y ∈ Q, ∀ x ∈ R y, c x ∈ V ∧ u y x ∈ V) ∧
      (k+1) * finrank ℚ V + k * (∑ y ∈ Q, (shared (· < ·) Q R A y).card) ≤
        (k+1) * finrank ℚ B + (Q.biUnion R).card + (k+1) * ∑ y ∈ Q, (A y).card := by
  induction Q using Finset.induction_on_max with
  | empty => exact ⟨B, le_rfl, by simp, by simp⟩
  | @insert y S last ih =>
    have ns : y ∉ S := fun hy => (lt_irrefl y) (last y hy)
    have hy := mem_insert_self y S
    obtain ⟨V, bv, mem, cost⟩ := ih (h.restrict (subset_insert y S))
    have known : ∀ x ∈ S.biUnion R, c x ∈ V := by
      intro x hx
      obtain ⟨z, hz, xz⟩ := mem_biUnion.mp hx
      exact (mem z hz x xz).1
    obtain ⟨Z, vz, new, bound⟩ := add_column k (R y) (A y) (S.biUnion R)
      (a y) (u y) c (L y) V (tr y) (sub y) (h.support y hy)
      (fun x hx => bv (h.eq y hy x hx)) known
    refine ⟨Z, bv.trans vz, ?_, ?_⟩
    · intro z hz x hx
      rcases mem_insert.mp hz with rfl | hz
      · exact new x hx
      · exact ⟨vz (mem z hz x hx).1, vz (mem z hz x hx).2⟩
    · have first : shared (· < ·) (insert y S) R A y = A y ∩ S.biUnion R := by
        ext x
        simp only [shared, mem_filter, mem_inter, mem_biUnion]
        refine and_congr_right fun _ => ⟨?_, ?_⟩
        · rintro ⟨z, hz, lt, hzx⟩
          exact ⟨z, (mem_insert.mp hz).resolve_left (ne_of_lt lt), hzx⟩
        · rintro ⟨z, hz, hzx⟩
          exact ⟨z, mem_insert_of_mem hz, last z hz, hzx⟩
      have rest : (∑ z ∈ S, (shared (· < ·) (insert y S) R A z).card) =
          ∑ z ∈ S, (shared (· < ·) S R A z).card := by
        refine sum_congr rfl fun z hz => congrArg Finset.card ?_
        ext x
        simp only [shared, mem_filter]
        refine and_congr_right fun _ => ⟨?_, ?_⟩
        · rintro ⟨w, hw, lt, hx⟩
          exact ⟨w, (mem_insert.mp hw).resolve_left (ne_of_lt (lt_trans lt (last z hz))), lt, hx⟩
        · rintro ⟨w, hw, lt, hx⟩
          exact ⟨w, mem_insert_of_mem hw, lt, hx⟩
      have e1 := card_union_add_card_inter (R y) (S.biUnion R)
      have e2 := card_sdiff_add_card_inter (R y) (S.biUnion R)
      rw [sum_insert ns, first, rest, sum_insert ns, biUnion_insert, Nat.mul_add,
        Nat.mul_add (k+1) (A y).card]
      omega

end Erdos917.ColumnElim
