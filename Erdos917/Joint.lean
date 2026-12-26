import Erdos917.PairedGap

/-!
# Joint budget for both errors and the deviation

Keeping the nonedge error allows the weighted overlap count.
The factor three halves follows from the shifted order bound.
-/

namespace Erdos917
open SimpleGraph Finset

variable {V : Type*} [Fintype V] (F : SimpleGraph V)

variable {F}

theorem ReciprocalLinks.both_errors (h : ReciprocalLinks F 2) :
    3/2 * (edgeError F 2 + 2 * nonedgeError F 2) ≤ scaleN V ^ 2 * (3 - mass F 2) := by
  have base : (Fintype.card V : ℝ) ≤ scaleN V * mass F 2 := by
    rw [show (Fintype.card V : ℝ) = ∑ _ : V, (1 : ℝ) by simp]
    unfold mass
    rw [mul_sum]
    apply sum_le_sum
    intro x _
    unfold recipWeight
    rw [← mul_div_assoc,mul_one,le_div_iff₀ (cost_pos F (by norm_num) x),one_mul]
    exact cost_le F x
  have bal := mass_balance F (k := 2) (by norm_num)
  have d : 0 ≤ 3 - mass F 2 :=
    nonneg_of_mul_nonneg_right ((mul_nonneg (by norm_num)
      (h.edgeError_nonneg (by norm_num))).trans h.mass_error) (pow_pos (scaleN_pos V) 2)
  have crude : edgeError F 2 + 2 * nonedgeError F 2 ≤ (arcs F).card * (3 - mass F 2) := by
    unfold scaleN at base
    linarith only [base,bal]
  have scale : 3/2 * (arcs F).card ≤ scaleN V ^ 2 := by
    unfold scaleN
    linarith only [h.arcs_bound (by norm_num),
      Nat.cast_nonneg (α := ℝ) (Fintype.card V),sq_nonneg (Fintype.card V : ℝ)]
  exact (mul_le_mul_of_nonneg_left crude (by norm_num : (0 : ℝ) ≤ 3/2)).trans
    (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right scale d)

/-- All terms on the left are nonnegative. -/
theorem ReciprocalLinks.joint_budget (h : ReciprocalLinks F 2) :
    (∑ x, deviation F x) + 3/2 * (edgeError F 2 + 2 * nonedgeError F 2) ≤
      6 * scaleN V ^ 2 - 9 * (arcs F).card := by
  rw [deviation_sum]
  have eq : (Fintype.card V : ℝ) * scaleN V ≤ scaleN V ^ 2 := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right (by unfold scaleN; linarith) (scaleN_pos V).le
  linarith only [h.both_errors,eq]

end Erdos917
