import Erdos917.RegionParts

/-!
# Why all vertices outside the largest set must meet it frequently
-/

namespace Erdos917.Region
open Finset
open scoped Classical

open SimpleGraph Profile

variable {V : Type*} {G : SimpleGraph V} {U S T A B C W : Finset V}
  {x y z u v w : V} {r b c d k : ℕ} {f : V → Fin 5} {L : V → V → Prop}

/-- All points with few neighbors in A, including those already in A. -/
noncomputable def fringe (G : SimpleGraph V) (U A : Finset V) (d : ℕ) :=
  U.filter fun x => (nbr G A x).card ≤ 2*d

theorem mem_fringe : x ∈ fringe G U A d ↔ x ∈ U ∧ (nbr G A x).card ≤ 2*d :=
  mem_filter

theorem Cut.fringe_sub (h : Cut G U A T L r b d) : A ⊆ fringe G U A d :=
  fun x m => mem_fringe.mpr ⟨h.row m,h.best.sparse x m⟩

theorem Dye.avoid_wedge (p : Dye G x y r f) (uv : G.Adj u v) (uw : G.Adj u w)
    (vw : G.Adj v w) (vv : f v ∈ ({1,2} : Finset (Fin 5)))
    (ww : f w ∈ ({1,2} : Finset (Fin 5))) : f u ∉ ({1,2} : Finset (Fin 5)) := by
  simp only [mem_insert,mem_singleton] at vv ww
  have vu := p.diff uv.symm (by omega)
  have wu := p.diff uw.symm (by omega)
  have ve := p.diff vw (by omega)
  simp only [mem_insert,mem_singleton]
  omega

theorem Cut.avoid (h : Cut G U A T L r b d) (xm : x ∈ fringe G U A d)
    (um : u ∈ fringe G U A d) (p : Dye G x y r f) :
    f u ∉ ({1,2} : Finset (Fin 5)) := by
  obtain ⟨xu,xr⟩ := mem_fringe.mp xm
  obtain ⟨uu,ur⟩ := mem_fringe.mp um
  let S := meet G T x u
  let P : Finset (Fin 5) := {1,2}
  have loss := tint_loss p.left (U := T) (B := S) inter_subset_left
  have many : A.card + 16*d ≤ S.card := h.shared xu uu xr ur
  have big : A.card < (S.filter fun z => f z ∈ P).card := by
    have cnt := tally_split S (fun z => f z ∈ P)
    rw [tally_filter S (fun z => f z ∈ P)] at cnt
    have rare : tally S (fun z => f z ∉ P) ≤ r := loss
    have := h.zone.small
    have := h.zone.rare
    have := h.zone.positive
    omega
  obtain ⟨v,vm,w,wm,vw⟩ := h.best.edge
    ((filter_subset _ _).trans ((meet_sub _ _ _ _).trans h.rest)) big
  obtain ⟨vs,vp⟩ := mem_filter.mp vm
  obtain ⟨ws,wp⟩ := mem_filter.mp wm
  exact p.avoid_wedge (mem_meet.mp vs).2.2.symm (mem_meet.mp ws).2.2.symm vw vp wp

theorem Cut.fringe_degree (h : Cut G U A T L r b d) (xm : x ∈ fringe G U A d) :
    (nbr G (fringe G U A d) x).card ≤ r := by
  obtain ⟨y,f,p⟩ := h.zone.color (mem_fringe.mp xm).1
  have a := tint_loss p.left (U := fringe G U A d) (Subset.refl _)
  rw [tally_filter,filter_true_of_mem] at a
  · exact a
  · exact fun z m => h.avoid xm (mem_nbr.mp m).1 p

theorem Cut.maximal (h : Cut G U A T L r b d) : fringe G U A d = A := by
  apply Eq.symm
  refine eq_of_subset_of_card_le h.fringe_sub (h.best.max _ (filter_subset _ _) ?_)
  intro x xm
  apply (h.fringe_degree xm).trans
  have := h.zone.rare
  have := h.zone.small
  omega

theorem Cut.dense (h : Cut G U A T L r b d) (m : y ∈ T) :
    2*d < (nbr G A y).card := by
  by_contra! low
  exact h.separate m (h.maximal ▸ mem_fringe.mpr ⟨h.rest m,low⟩)

theorem Cut.avoid_row (h : Cut G U A T L r b d) (xm : x ∈ A)
    (um : u ∈ A) (p : Dye G x y r f) : f u ≠ 1 ∧ f u ≠ 2 := by
  simpa only [mem_insert,mem_singleton,not_or] using
    h.avoid (h.fringe_sub xm) (h.fringe_sub um) p

end Erdos917.Region
