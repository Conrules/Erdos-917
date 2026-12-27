import Erdos917.ShiftScalar

/-!
# Summing rank estimates from a family of auxiliary anchors
-/

namespace Erdos917
open Finset

variable {V : Type*} {D : Finset V} {a b L t M : ℝ} {p q : V → ℝ}

theorem rank_aggregate (hL : 0 ≤ L) (ht : 0 ≤ t) (hM : 0 ≤ M)
    (hp : ∀ z ∈ D, 0 ≤ p z) (hq : ∀ z ∈ D, 0 ≤ q z)
    (prod : ∀ z ∈ D, ∃ x y : ℝ, 0 ≤ x ∧ 0 ≤ y ∧
      a-p z ≤ x ∧ b-q z ≤ y ∧ x*y ≤ M) :
    2*t*L*(D.card*(a+L*b)-2*((∑ z ∈ D, p z)+L*(∑ z ∈ D, q z))) ≤
      t^2*((a-L*b)^2+4*L*M)+(L*D.card)^2 := by
  rcases D.eq_empty_or_nonempty with e | non
  · rw [e,card_empty,Nat.cast_zero,sum_empty,sum_empty]
    simp only [zero_mul,mul_zero,zero_add,sub_zero]
    positivity
  have point (z) (hz : z ∈ D) :
      2*t*(L*D.card)*(a+L*b-2*(p z+L*q z)) ≤
        t^2*((a-L*b)^2+4*(L*M))+(L*D.card)^2 := by
    obtain ⟨x,y,hx,hy,X,Y,pay⟩ := prod z hz
    have sub : a-(p z+L*q z) ≤ x := by linarith only [X,mul_nonneg hL (hq z hz)]
    have sub' : L*b-(p z+L*q z) ≤ L*y := by
      linarith only [hp z hz,mul_le_mul_of_nonneg_left Y hL]
    have rem : x*(L*y) ≤ L*M := by linarith only [mul_le_mul_of_nonneg_left pay hL]
    exact rank_tangent hx (mul_nonneg hL hy) sub sub' rem ht (by positivity)
  have raw := sum_le_sum point
  rw [← mul_sum,sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul,sum_add_distrib,← mul_sum,
    sum_const,nsmul_eq_mul] at raw
  have pos : 0 < (D.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr non)
  apply le_of_mul_le_mul_left _ pos
  linarith only [raw]

end Erdos917