import Erdos917.Exterior
import Erdos917.ShoreDegree
import Erdos917.ThreeShores
import Erdos917.Nested

/-!
# The three exterior estimates together

Each shore contributes the product of its threshold with the sum
of thresholds. Its payment towards the common neighborhood uses
the actual shore size, since witnesses outside all four principal
sets contribute as well.
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {a b c : V}

theorem AnchorTriple.exterior_payment (t : AnchorTriple F a b c) (crit : EdgeCritical G 5)
    (nar : Narrow G F) (le : F ≤ G) :
    threshold F a b c * thresholds F a b c + 2 * ((common3 F a b c).card : ℝ) *
      (shore F a b c).card - 0.5*((common3 F a b c).card : ℝ)^2 - (cost F 4 a)^2 ≤
      4 * (extraCost F (shore F a b c) (cost F 4 a) + internalArcs F (shore F a b c)) := by
  have pair := t.swap.charge_opposite crit nar le
  rw [threshold_swap F a c b,shore_swap F a c b] at pair
  rw [thresholds,extraCost_eq,internalArcs]
  linarith only [shore_extended F a b c,t.charge_opposite crit nar le,pair,
    t.common_exterior crit nar le,threshold_square F a b c,
    Nat.cast_nonneg (α := ℝ) (shore F a b c).card]

theorem AnchorTriple.weighted_exterior (t : AnchorTriple F a b c) (crit : EdgeCritical G 5)
    (nar : Narrow G F) (le : F ≤ G)
    (minimum : ∀ z ∈ shore F a b c, cost F 4 a ≤ cost F 4 z)
    {d w : ℝ} (cap : cost F 4 a ≤ d) (pos : 0 < w)
    (hw : w ≤ 1.6*Fintype.card V-(cost F 4 a+cost F 4 b+cost F 4 c)-d) :
    w * (threshold F a b c * thresholds F a b c + 2 * ((common3 F a b c).card : ℝ) *
      (shore F a b c).card - 0.5*((common3 F a b c).card : ℝ)^2 - (cost F 4 a)^2) ≤
      (4*d+6*w) * extraCost F (shore F a b c) (cost F 4 a) := by
  linarith only [mul_le_mul_of_nonneg_left (t.exterior_payment crit nar le) pos.le,
    t.internal_by_degree crit nar le minimum cap pos hw]

theorem GreedyTriangle.shore_nonnegative (h : GreedyTriangle F a b c) :
    0 ≤ shoreExtra F a b c := by
  have pa : 0 ≤ extraCost F (shore F a b c) (cost F 4 a) :=
    sum_nonneg fun x _ => sub_nonneg.mpr (h.first x)
  have pb : 0 ≤ extraCost F (shore F b a c) (cost F 4 b) := sum_nonneg fun x hx =>
    sub_nonneg.mpr (h.second x ((mem_outNbr F).mpr ((mem_shore F).mp hx).2.2.1))
  have pc : 0 ≤ extraCost F (shore F c a b) (cost F 4 c) := sum_nonneg fun x hx =>
    sub_nonneg.mpr (h.third x (mem_inter.mpr
      ⟨(mem_outNbr F).mpr ((mem_shore F).mp hx).2.2.1,
        (mem_outNbr F).mpr ((mem_shore F).mp hx).2.2.2⟩))
  exact add_nonneg (add_nonneg pa pb) pc

theorem GreedyTriangle.exterior_combined (h : GreedyTriangle F a b c)
    (crit : EdgeCritical G 5) (nar : Narrow G F) (le : F ≤ G)
    (pos : 0 < 1.6*Fintype.card V-(cost F 4 a + cost F 4 b)-2*cost F 4 c) :
    (1.6*Fintype.card V-(cost F 4 a + cost F 4 b)-2*cost F 4 c) *
      ((thresholds F a b c)^2 + 2 * ((common3 F a b c).card : ℝ) *
        (2*Fintype.card V-(cost F 4 a+cost F 4 b+cost F 4 c)) -
        5.5*((common3 F a b c).card : ℝ)^2 -
        ((cost F 4 a)^2+(cost F 4 b)^2+(cost F 4 c)^2)) ≤
      (4*cost F 4 c+6*(1.6*Fintype.card V-(cost F 4 a + cost F 4 b)-2*cost F 4 c)) *
        shoreExtra F a b c := by
  have ma (z) (_ : z ∈ shore F a b c) := h.first z
  have mb (z) (hz : z ∈ shore F b c a) :=
    h.second z ((mem_outNbr F).mpr ((mem_shore F).mp hz).2.2.2)
  have mc (z) (hz : z ∈ shore F c a b) :=
    h.third z (mem_inter.mpr ⟨(mem_outNbr F).mpr ((mem_shore F).mp hz).2.2.1,
      (mem_outNbr F).mpr ((mem_shore F).mp hz).2.2.2⟩)
  have p := h.toAnchorTriple.weighted_exterior crit nar le ma (h.first c) pos (by linarith)
  have q := h.toAnchorTriple.rotate.weighted_exterior crit nar le mb h.bc_cost pos (by linarith)
  have r := h.toAnchorTriple.rotate.rotate.weighted_exterior crit nar le mc le_rfl pos (by linarith)
  rw [thresholds_rotate F a b c,common3_rotate F a b c,threshold_swap F b c a,
    shore_swap F b c a] at q
  rw [thresholds_rotate F b c a,thresholds_rotate F a b c,
    common3_rotate F b c a,common3_rotate F a b c] at r
  unfold thresholds at p q r ⊢
  unfold shoreExtra
  have count := mul_le_mul_of_nonneg_left (three_shores F a b c)
    (mul_nonneg pos.le (Nat.cast_nonneg (α := ℝ) (common3 F a b c).card))
  linarith only [p,q,r,count]

end Erdos917
