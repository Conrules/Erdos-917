import Erdos917.MatchSide

/-!
# Reducing the correction term on each retained internal edge

Of the vertices seeing just one anchor, only its nonneighbors
are relevant to an endpoint. Averaging over the two endpoints
charges two sevenths of each missing incidence.
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {a b c x y : V}

theorem misses_at_endpoint (F : SimpleGraph V) (a b c x : V) :
    ((missesThree F b c x).card : ℝ) ≤ (missesThree F a b c).card +
      (lackIn F (singleView F a b c) x : ℝ) := by
  have sub : missesThree F b c x ⊆
      missesThree F a b c ∪ (singleView F a b c).filter (fun p => ¬ F.Adj x p) := by
    intro z hz
    obtain ⟨b0,c0,x0⟩ := mem_missesThree.mp hz
    by_cases az : F.Adj a z
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_singleView.mpr ⟨az,b0,c0⟩,x0⟩)
    exact mem_union_left _ (mem_missesThree.mpr ⟨az,b0,c0⟩)
  unfold lackIn
  exact_mod_cast (card_le_card sub).trans (card_union_le _ _)

noncomputable def localWeight (F : SimpleGraph V) (a b c x : V) : ℝ :=
  cost F 4 x - cost F 4 a + 2/7*(lackIn F (singleView F a b c) x : ℝ)

noncomputable def localGain (F : SimpleGraph V) (a b c : V) : ℝ :=
  cost F 4 b - (2*(Fintype.card V+2 : ℝ)+4*((missesThree F a b c).card+5 : ℝ))/7

theorem AnchorTriple.local_internal (p : AnchorTriple F a b c) (crit : EdgeCritical G 5)
    (pair : Coupled G F) (le : F ≤ G)
    (hx : x ∈ shore F a b c) (hy : y ∈ shore F a b c) (xy : F.Adj x y) :
    pairPrice F a b c + localGain F a b c ≤
      localWeight F a b c x + localWeight F a b c y := by
  obtain ⟨bx,cx⟩ := ((mem_shore F).mp hx).2.2
  obtain ⟨by',cy⟩ := ((mem_shore F).mp hy).2.2
  have px : AnchorTriple F b c x := ⟨p.bc,bx,cx⟩
  have py : AnchorTriple F b c y := ⟨p.bc,by',cy⟩
  unfold pairPrice localGain localWeight
  linarith only [px.chain_cost crit pair le by' cy xy,
    py.chain_cost crit pair le bx cx xy.symm,misses_at_endpoint F a b c x,
    misses_at_endpoint F a b c y]

theorem AnchorTriple.local_weights (p : AnchorTriple F a b c) (crit : EdgeCritical G 5)
    (pair : Coupled G F) (le : F ≤ G)
    (minimum : ∀ z ∈ shore F a b c, cost F 4 a ≤ cost F 4 z) :
    PairWeights G F (shore F a b c) (localWeight F a b c)
      (pairPrice F a b c) (localGain F a b c) := by
  have base := p.pair_weights crit pair le minimum
  have inc (z : V) : cost F 4 z - cost F 4 a ≤ localWeight F a b c z :=
    le_add_of_nonneg_right (by positivity)
  refine ⟨fun x hx => (base.nonneg x hx).trans (inc x),?_,?_⟩
  · exact fun x hx y hy xy => (base.original x hx y hy xy).trans (add_le_add (inc x) (inc y))
  exact fun _ hx _ hy xy => p.local_internal crit pair le hx hy xy

theorem local_total (F : SimpleGraph V) (a b c : V) :
    (∑ x ∈ shore F a b c, localWeight F a b c x) =
      extraCost F (shore F a b c) (cost F 4 a) +
        2/7 * (holes F (shore F a b c) (singleView F a b c) : ℝ) := by
  simp only [localWeight,sum_add_distrib,← mul_sum,holes,Nat.cast_sum,extraCost]

end Erdos917
