import Erdos917.BridgeCount

/-!
# Counting all bridges in a fixed bipartite relation

Every bridge gives a cut function with a prescribed difference
on that edge and zero difference on all the others. Thus the map
taking vertex potentials to potential differences on the selected
edges is surjective.
-/

namespace Erdos917
open SimpleGraph Finset Module
open scoped Classical

variable {X Y : Type*} [Fintype X] [Fintype Y]

theorem fixed_bridges {H : X → Y → Prop} (T : Finset (X × Y))
    (all : ∀ e ∈ T, Bridge H e.1 e.2) :
    T.card ≤ Fintype.card X + Fintype.card Y := by
  let L : (X ⊕ Y → ℚ) →ₗ[ℚ] (↥T → ℚ) :=
    { toFun := fun f e => f (.inl e.val.1) - f (.inr e.val.2)
      map_add' := fun f g => by funext e; simp only [Pi.add_apply]; abel
      map_smul' := fun r f => by funext e; simp only [Pi.smul_apply, RingHom.id_apply,smul_sub] }
  have hit (e : ↥T) :
      (fun z : ↥T => if z = e then (1 : ℚ) else 0) ∈ LinearMap.range L := by
    obtain ⟨_,A,B,yes,no,cut⟩ := all _ e.property
    let f : X ⊕ Y → ℚ := Sum.elim (fun x => if A x then 1 else 0)
      (fun y => if B y then 1 else 0)
    refine ⟨f,?_⟩
    funext z
    change (if A z.val.1 then (1 : ℚ) else 0) - (if B z.val.2 then 1 else 0) = _
    by_cases eq : z = e
    · subst z
      simp [yes,no]
    have ne : z.val.1 ≠ e.val.1 ∨ z.val.2 ≠ e.val.2 := by
      by_contra! bad
      exact eq (Subtype.ext (Prod.ext bad.1 bad.2))
    have same := cut (all _ z.property).1 ne
    simp [eq,same]
  have onto : Function.Surjective L := by
    intro g
    have eq : g = ∑ e : ↥T, g e • (fun z : ↥T => if z = e then (1 : ℚ) else 0) := by
      funext z
      simp [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    change g ∈ LinearMap.range L
    rw [eq]
    exact (LinearMap.range L).sum_mem fun i _ => (LinearMap.range L).smul_mem _ (hit i)
  simpa only [finrank_pi,Fintype.card_sum,Fintype.card_coe] using
    LinearMap.finrank_le_finrank_of_surjective onto

end Erdos917
