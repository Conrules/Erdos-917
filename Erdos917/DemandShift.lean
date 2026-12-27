import Erdos917.DemandLeak

/-!
# Moving the cost of selected targets to their witnesses
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} {F : SimpleGraph V} {U B E W : Finset V}
    {e f : V → ℝ} {r g : ℝ} {p : V → V}

theorem Concentration.Prices.raise (a : Concentration.Prices F e W r g)
    (higher : ∀ z ∈ W, e z ≤ f z) : Concentration.Prices F f W r g := by
  refine ⟨fun x hx => (a.non x hx).trans (higher x hx),?_,?_,a.forbid⟩
  · intro x hx y hy xy
    exact (a.edge x hx y hy xy).trans (add_le_add (higher x hx) (higher y hy))
  intro x hx y hy z hz xy xz yz
  exact (a.triple x hx y hy z hz xy xz yz).trans
    (add_le_add (add_le_add (higher x hx) (higher y hy)) (higher z hz))

namespace Demand

noncomputable def moved (e : V → ℝ) (E : Finset V) (p : V → V) (z : V) :=
  e z + ∑ x ∈ E, if p x = z then e x else 0

theorem moved_ge (non : ∀ x ∈ E, 0 ≤ e x) (p : V → V) (z : V) :
    e z ≤ moved e E p z := by
  apply le_add_of_nonneg_right
  exact sum_nonneg fun x hx => by split <;> [exact non x hx; exact le_rfl]

theorem moved_at (inj : Set.InjOn p E) (e : V → ℝ) {x : V} (hx : x ∈ E) :
    moved e E p (p x) = e (p x)+e x := by
  unfold moved
  rw [sum_eq_single_of_mem x hx, if_pos rfl]
  exact fun y hy ne => if_neg (fun eq => ne (inj hy hx eq))

theorem moved_sum (sub : E ⊆ U) (sep : Disjoint U B) (dest : ∀ x ∈ E, p x ∈ B)
    (e : V → ℝ) :
    ∑ z ∈ (U \ E) ∪ B, moved e E p z = (∑ z ∈ U, e z)+(∑ z ∈ B, e z) := by
  let R := (U \ E) ∪ B
  have one (x : V) (hx : x ∈ E) :
      (∑ z ∈ R, if p x = z then e x else 0) = e x := by
    have mem : p x ∈ R := mem_union_right _ (dest x hx)
    rw [sum_eq_single_of_mem (p x) mem,if_pos rfl]
    exact fun z _ ne => if_neg ne.symm
  unfold moved
  rw [sum_add_distrib,sum_comm,sum_congr rfl one,
    sum_union (sep.mono_left sdiff_subset)]
  rw [← sum_sdiff sub (f := e)]
  ring

end Demand
end Erdos917