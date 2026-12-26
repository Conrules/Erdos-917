import Erdos917.Slack

/-!
# A joint estimate for the degree deviation and edge error

At shift two, the natural scale for the missing degrees is the
order plus two. Expanding a square and using the mass identity
controls both the degree deviation and the overlaps on edges.
-/

namespace Erdos917
open Finset SimpleGraph
open scoped Classical

noncomputable def scaleN (V : Type*) [Fintype V] : ℝ := Fintype.card V + 2
theorem scaleN_pos (V : Type*) [Fintype V] : 0 < scaleN V := by unfold scaleN; positivity

variable {V : Type*} [Fintype V] (F : SimpleGraph V)

noncomputable def deviation (x : V) : ℝ :=
  (3 * cost F 2 x - scaleN V)^2 / cost F 2 x

theorem deviation_nonneg (x : V) : 0 ≤ deviation F x :=
  div_nonneg (sq_nonneg _) (cost_pos F (by norm_num) x).le

theorem nbr_cost (x : V) : ((outNbr F x).card : ℝ) + cost F 2 x = scaleN V := by
  unfold cost scaleN
  rw [← add_assoc,← Nat.cast_add,out_lack]

theorem cost_le (x : V) : cost F 2 x ≤ scaleN V :=
  (le_add_of_nonneg_left (Nat.cast_nonneg _)).trans_eq (nbr_cost F x)

private theorem mass_base : (Fintype.card V : ℝ) ≤ scaleN V * mass F 2 := by
  unfold mass
  rw [mul_sum]
  calc
    _ = ∑ _x : V, (1 : ℝ) := by rw [sum_const,card_univ,nsmul_eq_mul,mul_one]
    _ ≤ _ := by
      refine sum_le_sum fun x _ => ?_
      unfold recipWeight
      rw [← mul_div_assoc,mul_one,le_div_iff₀ (cost_pos F (by norm_num) x),one_mul]
      exact cost_le F x

theorem deviation_sum : ∑ x, deviation F x =
    3 * Fintype.card V * scaleN V - 9 * (arcs F).card + scaleN V ^ 2 * mass F 2 := by
  have point (x : V) :
      deviation F x = 9 * cost F 2 x - 6 * scaleN V + scaleN V ^ 2 * recipWeight F 2 x := by
    have pos : 0 < cost F 2 x := cost_pos F (by norm_num) x
    unfold deviation recipWeight
    field_simp
    ring
  simp_rw [point]
  rw [sum_add_distrib,sum_sub_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul,← mul_sum]
  change 9 * totalCost F 2 - _ + _ = _
  rw [totalCost_eq]
  unfold scaleN mass
  ring

variable {F}

theorem ReciprocalLinks.mass_error (h : ReciprocalLinks F 2) :
    7/5 * edgeError F 2 ≤ scaleN V ^ 2 * (3 - mass F 2) := by
  have base := mass_base F
  have bal := mass_balance F (k := 2) (by norm_num)
  have non := nonedgeError_nonneg F (k := 2) (by norm_num)
  have pos := h.edgeError_nonneg (by norm_num)
  have d : 0 ≤ 3 - mass F 2 := by
    apply nonneg_of_mul_nonneg_right _ (by positivity :
      0 < ((arcs F).card : ℝ) + 4*((Fintype.card V : ℝ) + 2))
    linarith only [bal,non,pos,Nat.cast_nonneg (α := ℝ) (Fintype.card V)]
  have crude : edgeError F 2 ≤ (arcs F).card * (3 - mass F 2) := by
    unfold scaleN at base
    linarith only [base,bal,non]
  have scale : 7/5 * (arcs F).card ≤ scaleN V ^ 2 := by
    unfold scaleN
    linarith only [h.arcs_bound (by norm_num),
      Nat.cast_nonneg (α := ℝ) (Fintype.card V),sq_nonneg (Fintype.card V : ℝ)]
  exact (mul_le_mul_of_nonneg_left crude (by norm_num : (0 : ℝ) ≤ 7/5)).trans
    (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right scale d)

/-- Both terms on the left are nonnegative. -/
theorem ReciprocalLinks.deviation_budget (h : ReciprocalLinks F 2) :
    (∑ x, deviation F x) + 7/5 * edgeError F 2 ≤
      6 * scaleN V ^ 2 - 9 * (arcs F).card := by
  rw [deviation_sum]
  have eq : (Fintype.card V : ℝ) * scaleN V ≤ scaleN V ^ 2 := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right (by unfold scaleN; linarith) (scaleN_pos V).le
  linarith only [h.mass_error,eq]

end Erdos917
