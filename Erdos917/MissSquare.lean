import Erdos917.MissAccount

/-!
# Quadratic cost of supporting a family of lower bounds
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} {A B d h u w R r : ℝ}

theorem reserve_quadratic (hB : 0 ≤ B) (hu : 0 ≤ u) (hR : 0 ≤ R)
    (mass : A - B * w ≤ h) (reserve : h * (d - 5 * w) ≤ R)
    (shift : 5 * A + u - B * d ≤ r) :
    20 * u * A ≤ 20 * B * (R + u * w) + r ^ 2 := by
  rcases le_total A (B * w) with small | big
  · linarith only [mul_le_mul_of_nonneg_left small hu,mul_nonneg hB hR,sq_nonneg r]
  have gap : 0 ≤ A - B * w := sub_nonneg.mpr big
  have bill : (A - B * w) * (d - 5 * w) ≤ R := by
    rcases le_total (d - 5 * w) 0 with neg | pos
    · exact (mul_nonpos_of_nonneg_of_nonpos gap neg).trans hR
    exact (mul_le_mul_of_nonneg_right mass pos).trans reserve
  linarith only [mul_le_mul_of_nonneg_left bill hB,
    mul_le_mul_of_nonneg_left shift gap, sq_nonneg (10 * (A - B * w) - r)]

theorem reserve_sum (U : Finset V) (c H : V → ℝ) (hB : 0 ≤ B) (hR : 0 ≤ R)
    (mass : ∀ x ∈ U, A - B * c x ≤ H x)
    (reserve : ∀ x ∈ U, H x * (d - 5 * c x) ≤ R)
    (shift : 5 * A + U.card - B * d ≤ r) :
    20 * (U.card : ℝ) * A ≤ 20 * B * (R + ∑ x ∈ U, c x) + r ^ 2 := by
  rcases U.eq_empty_or_nonempty with empty | some
  · rw [empty,sum_empty,card_empty,Nat.cast_zero]
    linarith only [mul_nonneg hB hR,sq_nonneg r]
  obtain ⟨x,hx,low⟩ := U.exists_min_image c some
  have lo : (U.card : ℝ) * c x ≤ ∑ y ∈ U, c y := by
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_le_sum low
  have a := reserve_quadratic hB (Nat.cast_nonneg (α:=ℝ) U.card) hR (mass x hx)
    (reserve x hx) shift
  linarith only [a,mul_le_mul_of_nonneg_left lo hB]


end Erdos917
