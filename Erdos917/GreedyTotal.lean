import Erdos917.ThreeShores
import Erdos917.ShoreCost
import Erdos917.Nested
import Erdos917.GreedyAlgebra

/-!
# The finite bound on the retained subgraph

The three cyclic applications of the shore estimate all use the
largest of the three reference costs. Their sum has exactly the
form required by the cubic certificate.
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {a b c : V}

theorem GreedyTriangle.combined (h : GreedyTriangle F a b c)
    (crit : EdgeCritical G 5) (nar : Narrow G F) (le : F ≤ G)
    (pos : 0 < 1.6*Fintype.card V-(cost F 4 a + cost F 4 b)-2*cost F 4 c) :
    (1.6*Fintype.card V-(cost F 4 a + cost F 4 b)-2*cost F 4 c) *
      (thresholds F a b c * (thresholds F a b c + 2 * (common3 F a b c).card) -
        ((cost F 4 a)^2+(cost F 4 b)^2+(cost F 4 c)^2)) ≤
      4*(1.6*Fintype.card V-(cost F 4 a+cost F 4 b)) * shoreExtra F a b c := by
  have ma (z) (_ : z ∈ shore F a b c) := h.first z
  have mb (z) (hz : z ∈ shore F b c a) :=
    h.second z ((mem_outNbr F).mpr ((mem_shore F).mp hz).2.2.2)
  have mc (z) (hz : z ∈ shore F c a b) :=
    h.third z (mem_inter.mpr ⟨(mem_outNbr F).mpr ((mem_shore F).mp hz).2.2.1,
      (mem_outNbr F).mpr ((mem_shore F).mp hz).2.2.2⟩)
  have p := h.toAnchorTriple.weighted_payment crit nar le ma (h.first c) pos (by linarith)
  have q := h.toAnchorTriple.rotate.weighted_payment crit nar le mb h.bc_cost pos (by linarith)
  have r := h.toAnchorTriple.rotate.rotate.weighted_payment crit nar le mc le_rfl pos (by linarith)
  rw [thresholds_rotate F a b c,common3_rotate F a b c,threshold_swap F b c a,
    shore_swap F b c a] at q
  rw [thresholds_rotate F b c a,thresholds_rotate F a b c,
    common3_rotate F b c a,common3_rotate F a b c] at r
  unfold thresholds at p q r ⊢
  unfold shoreExtra
  linarith only [p,q,r]

theorem GreedyTriangle.total_lower (h : GreedyTriangle F a b c)
    (crit : EdgeCritical G 5) (nar : Narrow G F) (le : F ≤ G)
    (pos : 0 < (Fintype.card V : ℝ)) : 0.36298 * (Fintype.card V : ℝ)^2 ≤ totalCost F 4 :=
  greedy_bound pos (cost_pos F (by norm_num) a).le (h.first b) h.bc_cost h.room
    h.base (h.strong crit nar le) (thresholds_nonneg F a b c) (thresholds_lower F a b c)
    (h.combined crit nar le)

theorem Narrow.arcs_63702 (nar : Narrow G F) (crit : EdgeCritical G 5) (le : F ≤ G) :
    ((arcs F).card : ℝ) ≤ 0.63702 * (Fintype.card V : ℝ)^2 + 4 * Fintype.card V := by
  have non := totalCost_nonneg F (k := 4) (by norm_num)
  have main : 0.36298 * (Fintype.card V : ℝ)^2 ≤ totalCost F 4 := by
    rcases (Nat.cast_nonneg (α := ℝ) (Fintype.card V)).eq_or_lt with zero | pos
    · rw [← zero]
      simpa using non
    rcases lt_or_ge (totalCost F 4) (0.5 * (Fintype.card V : ℝ)^2) with low | enough
    · obtain ⟨a,b,c,h⟩ := greedy_triangle F pos low
      exact h.total_lower crit nar le pos
    linarith only [enough,sq_nonneg (Fintype.card V : ℝ)]
  rw [totalCost_eq] at main
  linarith only [main]

end Erdos917
