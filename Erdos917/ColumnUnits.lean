import Erdos917.ColumnCount

/-!
# Independent coordinate vectors for a group of targets
-/

namespace Erdos917.ColumnElim
open Finset Module Submodule
open scoped Classical

variable {X Y T : Type*} [Fintype X] [Fintype Y]

/-- A coordinate vector in the full array indexed by columns and rows. -/
noncomputable def unitAt (i : T) : T → ℚ :=
  fun j => if j = i then 1 else 0

omit [Fintype X] [Fintype Y] in
theorem unit_value (i j : T) :
    unitAt i j = if j = i then (1 : ℚ) else 0 := rfl

theorem units_le [Fintype T] (S : Finset T) (V : Submodule ℚ (T → ℚ))
    (h : ∀ i ∈ S, unitAt i ∈ V) : S.card ≤ finrank ℚ V := by
  let r : (T → ℚ) →ₗ[ℚ] (S → ℚ) :=
    { toFun := fun f i => f i
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have eq : V.map r = ⊤ := by
    apply top_unique
    intro f _
    have e : f = ∑ i : S, f i • r (unitAt (i : T)) := by
      funext j
      simp [sum_apply, unitAt, r]
    rw [e]
    exact (V.map r).sum_mem fun i _ =>
      (V.map r).smul_mem _ (mem_map_of_mem (h _ i.property))
  have le := finrank_map_le r V
  rw [eq, finrank_top, finrank_pi, Fintype.card_coe] at le
  exact le

/-- A coordinate vector on targets and zero at the other positions. -/
noncomputable def target (Q : Finset Y) (A : Y → Finset X) (y : Y) (x : X) :
    Y × X → ℚ :=
  if y ∈ Q ∧ x ∈ A y then unitAt (y, x) else 0

omit [Fintype X] [Fintype Y] in
theorem target_in {Q : Finset Y} {A : Y → Finset X} {y : Y} {x : X}
    (hy : y ∈ Q) (hx : x ∈ A y) : target Q A y x = unitAt (y, x) := by
  simp only [target, if_pos (And.intro hy hx)]

theorem target_free (Q : Finset Y) (A P : Y → Finset X) (sub : ∀ y, P y ⊆ A y) :
    Free Q P (target Q A) := by
  intro V mem
  let F : Y → Finset (Y × X) := fun y => (P y).image (Prod.mk y)
  have dis : (Q : Set Y).PairwiseDisjoint F := by
    intro y _ z _ ne
    apply Finset.disjoint_left.mpr
    intro e ey ez
    obtain ⟨x, _, rfl⟩ := mem_image.mp ey
    obtain ⟨w, _, eq⟩ := mem_image.mp ez
    exact ne (congrArg Prod.fst eq.symm)
  have ct : (Q.biUnion F).card = ∑ y ∈ Q, (P y).card := by
    rw [card_biUnion dis]
    exact sum_congr rfl fun y _ => card_image_of_injective _
      (fun a b e => congrArg Prod.snd e)
  rw [← ct]
  apply units_le
  intro i hi
  obtain ⟨y, hy, hz⟩ := mem_biUnion.mp hi
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
  rw [← target_in hy (sub y hx)]
  exact mem y hy x hx

end Erdos917.ColumnElim
