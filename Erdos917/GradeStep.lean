import Erdos917.GradeChain

/-!
# The incremental cost of adding one band of a column
-/

namespace Erdos917.ColumnElim
open Finset Module Submodule
open scoped Classical

variable {X Y J D W : Type*}
  [AddCommGroup D] [Module ℚ D] [FiniteDimensional ℚ D]
  [AddCommGroup W] [Module ℚ W] [FiniteDimensional ℚ W]
  {l t : ℕ} {a : X → D} {S R N : Finset X}

/-- After the earlier bands S have been exposed, the price of a
new independent direction is at least l/t positions. -/
def Rate (l t : ℕ) (a : X → D) (S R : Finset X) : Prop :=
  ∀ T ⊆ R, l * finrank ℚ (rows a (S ∪ R)) + t * T.card ≤
    l * finrank ℚ (rows a (S ∪ T)) + t * R.card

omit [FiniteDimensional ℚ D] in
theorem Chain.rate (C : Chain l a N) (i : ℕ) :
    Rate l (i+1) a (C.atLevel i) (C.band i) := by
  intro T tr
  have dis : Disjoint (C.atLevel i) T := by
    exact disjoint_left.mpr fun _ hs ht => (mem_sdiff.mp (tr ht)).2 hs
  have incl : C.atLevel i ∪ T ⊆ N := by
    have sub := union_subset_union (Subset.refl (C.atLevel i)) tr
    rw [C.split] at sub
    exact sub.trans (C.step i).2.1
  have b := (C.step i).2.2 (C.atLevel i ∪ T) subset_union_left incl
  rw [card_union_of_disjoint dis, C.cards, Nat.mul_add, Nat.mul_add] at b
  have e := congrArg (fun A => finrank ℚ (rows a A)) (C.split i)
  rw [e]
  omega

theorem Rate.increment (tr : Rate l t a S R)
    {T : Finset X} (sub : T ⊆ R) (V : Submodule ℚ W) (f : D →ₗ[ℚ] W)
    (old : ∀ x ∈ S ∪ T, f (a x) ∈ V) :
    l * finrank ℚ ↥(V ⊔ (rows a (S ∪ R)).map f) + t * T.card ≤
      l * finrank ℚ V + t * R.card := by
  have inside : (rows a (S ∪ T)).map f ≤ V := by
    rw [map_le_iff_le_comap, rows, span_le]
    rintro _ ⟨x,hx,rfl⟩
    exact old x hx
  have inc := image_increment _ _ V f (rows_mono (union_subset_union (Subset.refl _) sub)) inside
  have h := Nat.mul_le_mul_left l inc
  rw [Nat.mul_add, Nat.mul_add] at h
  have b := tr T sub
  omega


end Erdos917.ColumnElim
