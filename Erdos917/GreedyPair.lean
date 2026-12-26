import Erdos917.Select

/-!
# The first two choices of the greedy triangle

An upper bound on total cost produces two successive minima
whose shifted costs sum to less than the order. In particular,
a common neighbor exists.
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] (F : SimpleGraph V)

theorem degree_four (a : V) :
    (Fintype.card V : ℝ) - cost F 4 a ≤ (outNbr F a).card := by
  have count : ((outNbr F a).card : ℝ) + lack F a = Fintype.card V := by
    exact_mod_cast out_lack F a
  unfold cost
  linarith only [count]

theorem common_four (a b : V) :
    (Fintype.card V : ℝ) - cost F 4 a - cost F 4 b ≤
      ((outNbr F a ∩ outNbr F b).card : ℝ) := by
  have low := common_count F a b
  unfold scaleN cost at low
  unfold cost
  linarith only [low]

theorem least_cost (a : V) (first : ∀ y, cost F 4 a ≤ cost F 4 y) :
    Fintype.card V * cost F 4 a ≤ totalCost F 4 := by
  have base := sum_le_sum (s := univ) fun y _ => first y
  rw [sum_const,card_univ,nsmul_eq_mul] at base
  exact base

theorem first_pair_cost (a b : V) (first : ∀ y, cost F 4 a ≤ cost F 4 y)
    (second : ∀ y ∈ outNbr F a, cost F 4 b ≤ cost F 4 y) :
    (cost F 4 a)^2 + (Fintype.card V - cost F 4 a) * cost F 4 b ≤ totalCost F 4 := by
  have small : (∑ _y ∈ outNbr F a, (cost F 4 b - cost F 4 a)) ≤
      ∑ y ∈ outNbr F a, (cost F 4 y - cost F 4 a) :=
    sum_le_sum fun y hy => sub_le_sub (second y hy) le_rfl
  have big := small.trans (sum_le_sum_of_subset_of_nonneg (subset_univ _)
    fun y _ _ => sub_nonneg.mpr (first y))
  rw [sum_const,nsmul_eq_mul,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul] at big
  unfold totalCost
  linarith only [big,mul_le_mul_of_nonneg_right (degree_four F a)
    (sub_nonneg.mpr (first b))]

theorem cheap_pair (pos : 0 < (Fintype.card V : ℝ))
    (low : totalCost F 4 < 0.5 * (Fintype.card V : ℝ)^2) :
    ∃ a b, F.Adj a b ∧ (∀ y, cost F 4 a ≤ cost F 4 y) ∧
      (∀ y ∈ outNbr F a, cost F 4 b ≤ cost F 4 y) ∧
      cost F 4 a + cost F 4 b < Fintype.card V := by
  have non : (univ : Finset V).Nonempty := card_pos.mp
    (by rw [card_univ]; exact_mod_cast pos)
  obtain ⟨a,_,mina⟩ := exists_min_image univ (cost F 4) non
  have first := fun y => mina y (mem_univ y)
  have below : cost F 4 a < (Fintype.card V : ℝ) := by
    apply lt_of_mul_lt_mul_left _ pos.le
    linarith only [least_cost F a first,low,sq_nonneg (Fintype.card V : ℝ)]
  have deg : 0 < ((outNbr F a).card : ℝ) := (sub_pos.mpr below).trans_le (degree_four F a)
  obtain ⟨b,hb,second⟩ := exists_min_image (outNbr F a) (cost F 4)
    (card_pos.mp (by exact_mod_cast deg))
  refine ⟨a,b,(mem_outNbr F).mp hb,first,second,?_⟩
  by_contra! no
  have big : (Fintype.card V : ℝ) - cost F 4 a ≤ cost F 4 b := by linarith only [no]
  linarith only [mul_le_mul_of_nonneg_left big (sub_pos.mpr below).le,
    first_pair_cost F a b first second,low,
    sq_nonneg (2*cost F 4 a-(Fintype.card V : ℝ))]

end Erdos917
