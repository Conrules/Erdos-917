import Erdos917.RootedQuarter

/-!
# Every near-maximum root has many large private sets above the quarter bound
-/

namespace Erdos917.Rooted
open Finset SimpleGraph EdgeRows
open scoped Classical

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} [DecidableRel F.Adj]
  {v : V} {m : ℕ} {ε : ℝ}

noncomputable def exceptional (G : SimpleGraph V) (H : Finset V) (m : ℕ) :=
  H.filter fun y => ∃ T ⊆ within G H y, Private (traces G id id) T ∧ m < T.card

omit [Fintype V] in
theorem prune (G : SimpleGraph V) (H : Finset V) (m : ℕ) :
    let R := H \ exceptional G H m
    ∀ y ∈ R, TraceBound G (within G R y) m := by
  intro R y hy T hT p
  obtain ⟨mem,good⟩ := mem_sdiff.mp hy
  by_contra! gt
  apply good
  refine mem_filter.mpr ⟨mem,T,?_,p,gt⟩
  intro x hx
  obtain ⟨xr,adj⟩ := mem_within.mp (hT hx)
  exact mem_within.mpr ⟨(mem_sdiff.mp xr).1,adj⟩

theorem many_large (crit : EdgeCritical G 5) (le : F ≤ G)
    (high : ∀ u : V, ((outNbr F u).card : ℝ) ≤ (outNbr F v).card+ε*Fintype.card V/2)
    (pos : 0 < ε) (fit : (m:ℝ)^2+m+2 ≤ ε^3*Fintype.card V)
    (dense : (1/4+ε/2)*(Fintype.card V : ℝ)^2 < F.edgeFinset.card) :
    ε*Fintype.card V/2 < (exceptional G (outNbr F v) m).card := by
  by_contra! few
  let H := outNbr F v
  let R := H \ exceptional G H m
  have sz : (R.card : ℝ)+(exceptional G H m).card = H.card := by
    have inc : exceptional G H m ⊆ H := filter_subset _ _
    exact_mod_cast card_sdiff_add_card_eq_card inc
  have sub : R ⊆ outNbr G v := fun _ hu =>
    (mem_outNbr G).mpr (le ((mem_outNbr F).mp (mem_sdiff.mp hu).1))
  have cap (u : V) (_ : u ∉ R) :
      ((outNbr F u).card : ℝ) ≤ R.card+ε*Fintype.card V := by
    unfold H at sz
    linarith only [sz,high u,few]
  have q := (quarter crit le sub cap (prune G H m) pos fit).1
  exact (not_le.mpr dense) ((le_add_of_nonneg_right (sq_nonneg _)).trans q)

end Erdos917.Rooted
