import Erdos917.PairShore

/-!
# A rectangle after both endpoints of every matching edge are removed

The matched vertices pay the marked-edge bound first. The remaining
weights can be used on edges to an exterior set without reusing a
payment. This also covers shores with fewer than three vertices.
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} {G F : SimpleGraph V} {A I : Finset V} {f : V → V}
    {a : V → ℝ} {w d : ℝ}

theorem PairWeights.rest (p : PairWeights G F A a w d) (s : CoverMatch G A I f) :
    ∃ T ⊆ A, (T.card : ℝ) = A.card - 2*((A \ I).card : ℝ) ∧
      ∑ x ∈ T, a x ≤ (∑ x ∈ A, a x) - (A \ I).card*w := by
  refine ⟨I \ (A \ I).image f,sdiff_subset.trans s.stable.sub,?_,?_⟩
  · have sz : ((A \ I).card : ℝ) + I.card = A.card := by
      exact_mod_cast card_sdiff_add_card_eq_card s.stable.sub
    linarith only [s.unmatched_card,sz]
  have pos : 0 ≤ ∑ x ∈ A \ I, pairSlack a f w x := sum_nonneg fun _ hx => p.paid s hx
  rw [← s.slack_sum a w]
  exact le_add_of_nonneg_left pos

section
variable [Fintype V] {x y z : V} {m i q : ℕ}

theorem ShoreData.rest (s : ShoreData G F x (shore F x y z) m i q)
    (t : AnchorTriple F x y z) (crit : EdgeCritical G 5) (pair : Coupled G F) (le : F ≤ G)
    (minimum : ∀ p ∈ shore F x y z, cost F 4 x ≤ cost F 4 p) :
    ∃ T ⊆ shore F x y z, (T.card : ℝ) = (shore F x y z).card - 2*(m : ℝ) ∧
      extraCost F T (cost F 4 x) ≤ extraCost F (shore F x y z) (cost F 4 x) -
        m*pairPrice F x y z := by
  by_cases big : 3 ≤ (shore F x y z).card
  · obtain ⟨I,hi,size⟩ := s.exactCover big
    obtain ⟨_,col⟩ := (shore_anchors t.ab t.ac t.bc).binary crit le pair.narrow
    obtain ⟨_,mat⟩ := hi.matching col
    have pay := (t.pair_weights crit pair le minimum).rest mat
    rw [size] at pay
    exact pay
  have fit := s.targets (shore F x y z) (Subset.refl _) fun h => (big h).elim
  have zero : m = 0 := by have := s.cover.trans s.rank; omega
  refine ⟨_,Subset.refl _,?_,?_⟩ <;> simp [zero]

theorem ShoreData.rest_price (s : ShoreData G F x (shore F x y z) m i q)
    (t : AnchorTriple F x y z) (crit : EdgeCritical G 5) (pair : Coupled G F) (le : F ≤ G)
    (minimum : ∀ p ∈ shore F x y z, cost F 4 x ≤ cost F 4 p)
    (price : w = pairPrice F x y z ∨ w = pairPrice F x z y) :
    ∃ T ⊆ shore F x y z, (T.card : ℝ) = (shore F x y z).card - 2*(m : ℝ) ∧
      extraCost F T (cost F 4 x) ≤ extraCost F (shore F x y z) (cost F 4 x) - m*w := by
  rcases price with rfl | rfl
  · exact s.rest t crit pair le minimum
  have rev : AnchorTriple F x z y := ⟨t.ac,t.ab,t.bc.symm⟩
  rw [shore_swap F x y z] at s minimum ⊢
  exact s.rest rev crit pair le minimum

end
end Erdos917
