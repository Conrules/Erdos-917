import Erdos917.CommonDegree
import Erdos917.ExcessDegree
import Erdos917.ShoreCost

/-!
# Sharper control of ordered internal edges

Use the common neighborhood of the two other anchors and an
endpoint of the edge to bound its degree towards its own shore.
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {a b c : V}

theorem AnchorTriple.internal_by_degree (t : AnchorTriple F a b c) (crit : EdgeCritical G 5)
    (nar : Narrow G F) (le : F ≤ G)
    (minimum : ∀ z ∈ shore F a b c, cost F 4 a ≤ cost F 4 z)
    {d w : ℝ} (cap : cost F 4 a ≤ d) (pos : 0 < w)
    (hw : w ≤ 1.6*Fintype.card V-(cost F 4 a+cost F 4 b+cost F 4 c)-d) :
    2*w * internalArcs F (shore F a b c) ≤
      (2*d+w) * extraCost F (shore F a b c) (cost F 4 a) := by
  refine charge_by_degree F _ _ pos (lt_of_lt_of_le (cost_pos F (by norm_num) a) cap)
    minimum ?_ ?_
  · intro x hx y hy xy
    linarith only [t.internal_cost crit nar le hx hy xy,cap,hw]
  intro x hx y hy xy
  linarith only [t.neighbor_cap crit nar le hx hy xy,cap]

theorem AnchorTriple.payment_by_degree (t : AnchorTriple F a b c) (crit : EdgeCritical G 5)
    (nar : Narrow G F) (le : F ≤ G)
    (minimum : ∀ z ∈ shore F a b c, cost F 4 a ≤ cost F 4 z)
    {d w : ℝ} (cap : cost F 4 a ≤ d) (pos : 0 < w)
    (hw : w ≤ 1.6*Fintype.card V-(cost F 4 a+cost F 4 b+cost F 4 c)-d) :
    w * (threshold F a b c * (thresholds F a b c + 2 * (common3 F a b c).card)
        - (cost F 4 a)^2) ≤
      (4*d+6*w) * extraCost F (shore F a b c) (cost F 4 a) := by
  linarith only [mul_le_mul_of_nonneg_left (t.shore_payment crit nar le) pos.le,
    t.internal_by_degree crit nar le minimum cap pos hw]

end Erdos917
