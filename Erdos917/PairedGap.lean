import Erdos917.Exchange

/-!
# Paying the squared differences on nonedges

For endpoints of small cost product use the ratio error on the
nonedge. If both costs are large, the degree deviations suffice
to pay the remainder.
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

theorem high_deviation {a N : ℝ} (p : 0 < a) (hi : 0.64*N ≤ a) :
    1.25*N ≤ (3*a-N)^2 / a := by
  rw [le_div_iff₀ p]
  linarith only [sq_nonneg a,mul_le_mul_of_nonneg_right hi p.le,
    mul_le_mul_of_nonneg_right (show 0 ≤ 3*a-N - 1.4*a by linarith)
      (show 0 ≤ 3*a-N + 1.4*a by linarith)]

theorem paired_gap {a b N : ℝ} (ha : 0 < a) (hb : 0 < b)
    (ua : a ≤ N) (ub : b ≤ N) :
    (a-b)^2 ≤ 0.64*N^2 * (a * (1/b) + b * (1/a) - 2) +
      0.02*N * ((3*a-N)^2 / a + (3*b-N)^2 / b) := by
  have pos := ha.trans_le ua
  have eq : a * (1/b) + b * (1/a) - 2 = (a-b)^2 / (a*b) := by
    field_simp
    ring
  rw [eq,← mul_div_assoc]
  have ab := mul_pos ha hb
  rcases le_total (a*b) (0.64*N^2) with lo | hi
  · exact le_add_of_le_of_nonneg ((le_div_iff₀ ab).mpr
      (by linarith only [mul_le_mul_of_nonneg_right lo (sq_nonneg (a-b))])) (by positivity)
  have la : 0.64*N ≤ a := by
    apply le_of_mul_le_mul_right _ pos
    linarith only [hi,mul_le_mul_of_nonneg_left ub ha.le]
  have lb : 0.64*N ≤ b := by
    apply le_of_mul_le_mul_right _ pos
    linarith only [hi,mul_le_mul_of_nonneg_right ua hb.le]
  have base : 0.64*(a-b)^2 ≤ 0.64*N^2 * (a-b)^2 / (a*b) := by
    rw [le_div_iff₀ ab]
    linarith only [mul_le_mul_of_nonneg_right (mul_le_mul ua ub hb.le pos.le)
      (sq_nonneg (a-b))]
  have dist : (a-b)^2 ≤ (0.36*N)^2 := by
    linarith only [mul_nonneg (show 0 ≤ 0.36*N - (a-b) by linarith)
      (show 0 ≤ 0.36*N + (a-b) by linarith)]
  linarith only [base,dist,sq_nonneg N,
    mul_le_mul_of_nonneg_left (high_deviation ha la) pos.le,
    mul_le_mul_of_nonneg_left (high_deviation hb lb) pos.le]

variable {V : Type*} [Fintype V] (F : SimpleGraph V)

theorem nonedge_pairs :
    (∑ x, ∑ y ∈ absent F x,
      (cost F 2 x * recipWeight F 2 y + cost F 2 y * recipWeight F 2 x - 2)) =
      2 * nonedgeError F 2 := by
  have rev : (∑ x, ∑ y ∈ absent F x, cost F 2 y * recipWeight F 2 x) =
      ∑ x, ∑ y ∈ absent F x, cost F 2 x * recipWeight F 2 y :=
    sum_reverse (R := fun x y => ¬F.Adj x y) (fun _ _ h e => h e.symm)
      (fun x y => cost F 2 y * recipWeight F 2 x)
  have eq (x : V) : (absent F x).card = lack F x := rfl
  simp only [sum_sub_distrib,sum_add_distrib]
  rw [rev]
  simp only [sum_const,eq,nsmul_eq_mul,← sum_mul]
  simp_rw [← mul_sum]
  unfold nonedgeError nonMass
  change _ = 2 * ((∑ x, cost F 2 x * ∑ y ∈ absent F x, recipWeight F 2 y) - _)
  linarith only [lack_total F]

theorem deviation_pairs :
    (∑ x, ∑ y ∈ absent F x, (deviation F x + deviation F y)) ≤
      2 * ∑ x, cost F 2 x * deviation F x := by
  have rev : (∑ x, ∑ y ∈ absent F x, deviation F y) =
      ∑ x, ∑ _y ∈ absent F x, deviation F x :=
    sum_reverse (R := fun x y => ¬F.Adj x y) (fun _ _ h e => h e.symm)
      (fun _ y => deviation F y)
  simp only [sum_add_distrib,rev,← two_mul,sum_const,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_right ?_ (deviation_nonneg F x)
  change (lack F x : ℝ) ≤ cost F 2 x
  unfold cost
  linarith

theorem squaredGaps_bound :
    squaredGaps F ≤ 1.28 * scaleN V ^ 2 * nonedgeError F 2 +
      0.04 * scaleN V * ∑ x, cost F 2 x * deviation F x := by
  have raw : squaredGaps F ≤ ∑ x, ∑ y ∈ absent F x,
      (0.64 * scaleN V ^ 2 *
        (cost F 2 x * recipWeight F 2 y + cost F 2 y * recipWeight F 2 x - 2) +
        0.02 * scaleN V * (deviation F x + deviation F y)) :=
    sum_le_sum fun x _ => sum_le_sum fun y _ =>
      paired_gap (cost_pos F (by norm_num) x) (cost_pos F (by norm_num) y)
        (cost_le F x) (cost_le F y)
  simp only [sum_add_distrib,← mul_sum] at raw
  have dev := mul_le_mul_of_nonneg_left (deviation_pairs F) (scaleN_pos V).le
  simp only [sum_add_distrib] at dev
  rw [nonedge_pairs] at raw
  linarith only [raw,dev]

end Erdos917
