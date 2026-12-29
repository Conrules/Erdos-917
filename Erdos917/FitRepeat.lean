import Erdos917.FitFibers

/-!
# Recovering separate copies from a different set of occurrences at each incidence
-/

namespace Erdos917.TraceFit
open Finset SimpleGraph Submodule Module
open scoped Classical

variable {V C R : Type*} [Fintype C] [Fintype R] {G : SimpleGraph V}
  {X : Finset V} {P : V → V → Prop} {k t : ℕ}
  {z : C → V} {U : R → C → ℚ} {x p : V} {c : C}

theorem Repeated.unit (h : Repeated G X P z U k)
    (hx : x ∈ X) (px : G.Adj p x) (ok : P p x) (i : Fin k) :
    ∃ a : R → ℚ, value (combine k z U) a (x,i) = 1 ∧
      ∀ y ∈ X, ∀ j, value (combine k z U) a (y,j) ≠ 0 → G.Adj p y ∧ (y = x → j = i) := by
  obtain ⟨e,pass⟩ := h p x hx px ok
  obtain ⟨b,test⟩ := decode e i
  choose a on away using fun l => (pass l).evaluation hx k
  let M := combine k z U
  let g := fun r => ∑ l, b l * a l r
  have base (j : Fin k) : value M g (x,j) = if i = j then 1 else 0 := by
    unfold g M
    rw [value_combination]
    simp only [on]
    exact test j
  refine ⟨g,(base i).trans (if_pos rfl),fun y hy j ne => ⟨?_,?_⟩⟩
  · by_contra ny
    apply ne
    unfold g
    rw [value_combination]
    apply sum_eq_zero
    intro l _
    rw [away l y hy ny j,mul_zero]
  intro eq
  subst y
  by_contra neq
  exact ne ((base j).trans (if_neg (Ne.symm neq)))

theorem Repeated.fits (h : Repeated G X P z U k)
    (hk : 0 < k) (size : Fintype.card R ≤ k*t) : Fits G X P t := by
  let e := (Fintype.equivFin R).symm
  let W := fun j => combine k z U (e j)
  refine ⟨k,Fintype.card R,hk,size,W,?_⟩
  intro p x hx px ok i
  obtain ⟨a,one,off⟩ := h.unit hx px ok i
  have eq (y : V × Fin k) : value W (a ∘ e) y = value (combine k z U) a y :=
    e.sum_comp (fun r => a r * combine k z U r y)
  exact ⟨a ∘ e,(eq _).trans one,fun y hy j nz =>
    off y hy j (fun h => nz ((eq _).trans h))⟩

end Erdos917.TraceFit
