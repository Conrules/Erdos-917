import Erdos917.IdlePrice
import Erdos917.DegreeEstimates

/-!
# A common upper bound for different exterior counts

The same internal arc allowance works with any lower bound on the
exterior holes, up to the two units of slack per vertex. This includes
the rectangle coming from vertices outside the service set. On a shore
of size at most two the slack absorbs all the internal arcs.
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {a b c : V}
    {m i q : ℕ} {M r : ℝ}

noncomputable def shoreArcs (F : SimpleGraph V) (A : Finset V) : ℝ :=
  if 3 ≤ A.card then internalArcs F A else 0

omit [Fintype V] in
theorem arcs_slack (F : SimpleGraph V) (A : Finset V) :
    internalArcs F A ≤ shoreArcs F A + 2*(A.card : ℝ) := by
  unfold shoreArcs
  split_ifs with big
  · exact le_add_of_nonneg_right (by positivity)
  have low : (A.card : ℝ) ≤ 2 := by exact_mod_cast Nat.le_of_lt_succ (not_le.mp big)
  unfold internalArcs
  linarith only [mul_le_mul_of_nonneg_right low (Nat.cast_nonneg (α := ℝ) A.card),
    Nat.cast_nonneg (α := ℝ) (holes F A A)]

theorem ShoreData.variable_estimate (s : ShoreData G F a (shore F a b c) m i q)
    (t : AnchorTriple F a b c) (crit : EdgeCritical G 5) (nar : Narrow G F) (le : F ≤ G)
    (payment : M ≤ holes F (shore F a b c) (exterior F a b c) +
      2*((shore F a b c).card : ℝ)) :
    (holes F (shore F a b c) (shore F b a c) : ℝ) +
      holes F (shore F a b c) (shore F c a b) + (common3 F a b c).card * (q : ℝ) +
      M - (shore F a b c).card * (cost F 4 a - (shore F a b c).card) ≤
    extraCost F (shore F a b c) (cost F 4 a) + shoreArcs F (shore F a b c) := by
  have touch : (q : ℝ) * (common3 F a b c).card ≤ holes F (shore F a b c) (common3 F a b c) :=
    by exact_mod_cast s.touch_lower t crit nar le
  have slack := arcs_slack F (shore F a b c)
  rw [internalArcs] at slack
  rw [extraCost_eq]
  linarith only [payment,touch,slack,shore_extended F a b c]

theorem ShoreData.arc_price (s : ShoreData G F a (shore F a b c) m i q)
    (t : AnchorTriple F a b c) (crit : EdgeCritical G 5) (nar : Narrow G F) (le : F ≤ G)
    (minimum : ∀ z ∈ shore F a b c, cost F 4 a ≤ cost F 4 z) :
    shoreArcs F (shore F a b c) ≤
      m * cost F 4 a + extraCost F (shore F a b c) (cost F 4 a) := by
  unfold shoreArcs
  split_ifs with big
  · exact s.arc_cover t crit nar le minimum big
  exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) (cost_pos F (by norm_num) a).le)
    (sum_nonneg fun z hz => sub_nonneg.mpr (minimum z hz))

theorem ShoreData.arc_reserve (s : ShoreData G F a (shore F a b c) m i q)
    (t : AnchorTriple F a b c) (crit : EdgeCritical G 5) (pair : Coupled G F) (le : F ≤ G)
    (minimum : ∀ z ∈ shore F a b c, cost F 4 a ≤ cost F 4 z) (slope : 0 ≤ r) :
    2*r * shoreArcs F (shore F a b c) ≤
    2*r*m*(2*(m : ℝ) + (cost F 4 a - (shore F a b c).card)) +
      (r^2*m^2 + (cost F 4 a - (shore F a b c).card)^2 +
      4*(extraCost F (shore F a b c) (cost F 4 a) - m * pairPrice F a b c)) := by
  unfold shoreArcs
  split_ifs with big
  · exact s.unmatched_cover t crit pair le minimum big slope
  have price : 0 ≤ cost F 4 a - (shore F a b c).card := by
    linarith only [shore_margin F a b c]
  have rest := s.remaining t crit pair le minimum
  rw [mul_zero]
  positivity

end Erdos917
