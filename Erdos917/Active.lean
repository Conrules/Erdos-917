import Erdos917.Balanced
import Erdos917.Sampling
import Erdos917.Private

/-!
# Active rows and certificates in subrectangles

Only rows with at least `k` points in the current level are used.
The graph is completed outside the next level, and the active rows are
intersected with it. This keeps both shores fixed as the thresholds vary.
-/

namespace Erdos917
open Finset
open scoped Classical

variable {X Y I J : Type*} {k : ℕ}

/-- Rows that are long on a specified set of points. -/
def active (P : I → Set X) (S : Finset X) (k : ℕ) (i : I) : Prop :=
  k ≤ (S.filter (· ∈ P i)).card

/-- Restrict the rows active on `S` to the larger set `U`. -/
def restricted (P : I → Set X) (S U : Finset X) (k : ℕ)
    (i : {i // active P S k i}) : Set X := {x | x ∈ P i.val ∧ x ∈ U}

/-- Make all pairs outside a rectangle present. -/
def completeOutside (H : X → Y → Prop) (U : Finset X) (W : Finset Y)
    (x : X) (y : Y) : Prop := x ∈ U → y ∈ W → H x y

theorem Bridge.restrict {H H' : X → Y → Prop} {x : X} {y : Y} (br : Bridge H x y)
    (hit : H' x y) (le : ∀ u v, H' u v → H u v) : Bridge H' x y := by
  obtain ⟨_,L,R,hl,hr,h⟩ := br
  exact ⟨hit,L,R,hl,hr,fun u v huv => h (le u v huv)⟩

theorem Certified.restrict {H : X → Y → Prop} {P : I → Set X} {Q : J → Set Y}
    {x : X} {y : Y} (c : Certified H P Q x y)
    {S U : Finset X} {T W : Finset Y}
    (hx : x ∈ U) (hy : y ∈ W) (hs : x ∈ S) (ht : y ∈ T)
    (nx : x ∉ short P S k) (ny : y ∉ short Q T k) :
    Certified (completeOutside H U W) (restricted P S U k) (restricted Q T W k) x y := by
  obtain ⟨i,j,br⟩ := c
  have hi : active P S k i := le_of_not_gt fun h =>
    nx (mem_filter.mpr ⟨hs,i,br.1.1,h⟩)
  have hj : active Q T k j := le_of_not_gt fun h =>
    ny (mem_filter.mpr ⟨ht,j,br.1.2.1,h⟩)
  refine ⟨⟨i,hi⟩,⟨j,hj⟩,br.restrict ?_ ?_⟩
  · exact ⟨⟨br.1.1,hx⟩,⟨br.1.2.1,hy⟩,fun _ _ => br.1.2.2⟩
  · exact fun _ _ e => ⟨e.1.1,e.2.1.1,e.2.2 e.1.2 e.2.1.2⟩

variable [Fintype X] [Fintype I] {P : I → Set X} {A : I → Finset X}

/-- Enumerate the representatives of each active row. Across all these
rows, the number of occurrences of any point is at most its original load. -/
theorem Balanced.samples (h : Balanced P k A) (s : ℕ) :
    let S := level (load A) s
    let U := level (load A) (s + 1)
    ∃ a : Fin k → {i // active P S k i} → X,
      (∀ t i, a t i ∈ restricted P S U k i) ∧
      (∀ i, Function.Injective fun t => a t i) ∧ ∀ x, hits a x ≤ load A x := by
  intro S U
  let L := {i // active P S k i}
  have hl (i : L) : (A i.val).card = k ∧ A i.val ⊆ U := h.support i.val s i.property
  let e (i : L) := (equivFinOfCardEq (hl i).1).symm
  let a (t : Fin k) (i : L) := (e i t).val
  have mem (t : Fin k) (i : L) : a t i ∈ A i.val := (e i t).property
  have inj (i : L) : Function.Injective fun t => a t i :=
    fun _ _ he => (e i).injective (Subtype.ext he)
  refine ⟨a,fun t i => ⟨h.subset _ _ (mem t i),(hl i).2 (mem t i)⟩,inj,?_⟩
  intro x
  unfold hits
  rw [sum_comm]
  calc
    _ ≤ ∑ i : L, if x ∈ A i.val then 1 else 0 := by
      apply sum_le_sum
      intro i _
      by_cases hx : x ∈ A i.val
      · rw [if_pos hx]
        exact collision_le_one _ (inj i) x
      · have ne (t : Fin k) : a t i ≠ x := fun he => hx (he ▸ mem t i)
        simp [hx,ne]
    _ ≤ load A x := by
      unfold load
      rw [← Fintype.sum_subtype_add_sum_subtype (active P S k)]
      exact Nat.le_add_right _ _

end Erdos917
