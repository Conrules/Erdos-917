import Erdos917.MissAccount
import Erdos917.Internal

/-!
# A lower bound on all four-cliques through a vertex from the cost of its nonneighbors
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {a b c x y z : V} {P S T : ℝ}

theorem hidden_le_absent (F : SimpleGraph V) (a b c : V)
    (floor : ∀ w ∈ absent F a, P ≤ cost F 4 w) :
    hiddenReserve F a b c P ≤ extraCost F (absent F a) P := by
  have inc : missesThree F a b c ⊆ absent F a :=
    fun _ hw => (mem_absent F).mpr (mem_missesThree.mp hw).1
  exact sum_le_sum_of_subset_of_nonneg inc fun w hw _ => sub_nonneg.mpr (floor w hw)

theorem AnchorTriple.absent_charge (h : AnchorTriple F a x y)
    (crit : EdgeCritical G 5) (pair : Coupled G F) (le : F ≤ G)
    (floor : ∀ w ∈ absent F a, P ≤ cost F 4 w) (hz : z ∈ common3 F a x y)
    (small : cost F 4 a + cost F 4 x + cost F 4 y + cost F 4 z ≤ S) :
    max (5 * ((Fintype.card V : ℝ)+2)-3*S) 0 *
      max (9 * ((Fintype.card V : ℝ)+2)-5*S-P) 0 ≤ extraCost F (absent F a) P := by
  have hold (w) (hw : w ∈ missesThree F a x y) :=
    floor w ((mem_absent F).mpr (mem_missesThree.mp hw).1)
  refine le_trans ?_ (hidden_le_absent F a x y floor)
  have first : max (5*((Fintype.card V : ℝ)+2)-3*S) 0 ≤
      ((terminals G F (fourAt a x y z)).card : ℝ) :=
    max_le (by linarith only [h.terminal_volume crit pair le hz,small]) (Nat.cast_nonneg _)
  refine le_trans (mul_le_mul_of_nonneg_right first (le_max_right _ _)) ?_
  rcases le_total (9*((Fintype.card V : ℝ)+2)-5*S-P) 0 with l|l
  · rw [max_eq_right l,mul_zero]
    exact hiddenReserve_nonneg hold
  rw [max_eq_left l]
  refine le_trans ?_ (h.terminal_reserve crit pair le hold hz)
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  linarith only [small]

theorem AnchorTriple.absent_excludes (h : AnchorTriple F a x y)
    (crit : EdgeCritical G 5) (pair : Coupled G F) (le : F ≤ G)
    (floor : ∀ w ∈ absent F a, P ≤ cost F 4 w) (hz : z ∈ common3 F a x y)
    (small : extraCost F (absent F a) P < max (5 * ((Fintype.card V : ℝ)+2)-3*S) 0 *
      max (9 * ((Fintype.card V : ℝ)+2)-5*S-P) 0) :
    S < cost F 4 a + cost F 4 x + cost F 4 y + cost F 4 z :=
  lt_of_not_ge fun hle => not_lt.mpr (h.absent_charge crit pair le floor hz hle) small


end Erdos917
