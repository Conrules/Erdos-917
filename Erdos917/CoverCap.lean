import Erdos917.CoverDegree
import Erdos917.ShoreJoint

/-!
# Two joint constraints on each side

The degree estimate for the retained cover gives the first bound.
The combined internal and exterior count gives the second bound.
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {a b c : V}
    {m i q : ℕ} {A : Finset V}

theorem ShoreData.cap_estimate {m i q : ℕ} (h : ShoreData G F a (shore F a b c) m i q)
    (t : AnchorTriple F a b c) (crit : EdgeCritical G 5) (nar : Narrow G F) (le : F ≤ G)
    (minimum : ∀ z ∈ shore F a b c, cost F 4 a ≤ cost F 4 z) :
    (holes F (shore F a b c) (shore F b a c) : ℝ) +
      holes F (shore F a b c) (shore F c a b) + (common3 F a b c).card * (q : ℝ) +
      ((shore F a b c).card - (q : ℝ)) * ((shore F a b c).card - (q : ℝ) - m) -
      (shore F a b c).card * (cost F 4 a - (shore F a b c).card) ≤
    2*extraCost F (shore F a b c) (cost F 4 a) + m * cost F 4 a := by
  by_cases big : 3 ≤ (shore F a b c).card
  · linarith only [h.estimate t crit nar le,h.arc_cover t crit nar le minimum big]
  have size : (q : ℝ) + m ≤ (shore F a b c).card := by exact_mod_cast h.size
  have small : ((shore F a b c).card : ℝ) ≤ 2 := by exact_mod_cast Nat.le_of_lt_succ (not_le.mp big)
  have low : 4 ≤ cost F 4 a := by unfold cost; exact le_add_of_nonneg_left (Nat.cast_nonneg _)
  have zero : 0 ≤ extraCost F (shore F a b c) (cost F 4 a) :=
    sum_nonneg fun x hx => sub_nonneg.mpr (minimum _ hx)
  have fit : (shore F a b c).card + (q : ℝ) - m ≤ cost F 4 a := by
    linarith only [low,size,small,Nat.cast_nonneg (α := ℝ) m]
  linarith only [h.joint_estimate t crit nar le,zero,mul_le_mul_of_nonneg_left fit
    (Nat.cast_nonneg (α := ℝ) m)]

end Erdos917
