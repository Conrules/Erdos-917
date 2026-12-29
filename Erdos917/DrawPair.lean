import Erdos917.DrawLaw

/-!
# Covariance of two avoidance events and a lower bound for one event
-/

namespace Erdos917.Draw
open Finset SimpleGraph
open scoped Classical

variable {V : Type*} [Fintype V] {x : V} {S T W : Finset V} {p : ℝ}


noncomputable def missing (p : ℝ) (S : Finset V) := (1-p)^S.card

noncomputable def diff (p : ℝ) (S : Finset V) (f : V → Bool) := missing p S - skip S f

theorem covariance (p : ℝ) (a : x ∉ S) (b : x ∉ T) :
    (∑ f, atPoint p x f * (diff p S f * diff p T f)) =
      p*(missing p (S ∪ T) - missing p S * missing p T) := by
  have expand (f : V → Bool) :
      atPoint p x f * (diff p S f * diff p T f) =
        atPoint p x f * skip (S ∪ T) f - atPoint p x f * skip S f * missing p T -
        atPoint p x f * skip T f * missing p S + atPoint p x f * (missing p S*missing p T) := by
    rw [← skip_mul]
    unfold diff
    ring
  have h : x ∉ S ∪ T := by simp [a,b]
  simp_rw [expand]
  rw [sum_add_distrib,sum_sub_distrib,sum_sub_distrib,← sum_mul,← sum_mul,← sum_mul,
    avoid p a,avoid p b,avoid p h,retained]
  unfold missing
  ring

omit [Fintype V]

theorem missing_le (a : 0 ≤ p) (b : p ≤ 1) (S : Finset V) : missing p S ≤ 1 :=
  pow_le_one₀ (by linarith) (by linarith)

theorem joint (a : 0 ≤ p) (b : p ≤ 1) (S T : Finset V) :
    missing p (S ∪ T) - missing p S * missing p T ≤ p*(S ∩ T).card := by
  have id : missing p S * missing p T = missing p (S ∪ T) * missing p (S ∩ T) := by
    unfold missing
    rw [← pow_add,← pow_add,card_union_add_card_inter]
  rw [id,← mul_one_sub]
  apply le_trans (mul_le_of_le_one_left (sub_nonneg.mpr (missing_le a b _)) (missing_le a b _))
  have h := one_add_mul_le_pow (show -2 ≤ -p by linarith) (S ∩ T).card
  unfold missing
  rw [← sub_eq_add_neg] at h
  linarith

theorem strong (a : 0 ≤ p) (b : p ≤ 1/2) : Real.exp (-2*p) ≤ 1-p := by
  rw [neg_mul,Real.exp_neg,inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (2*p)) (show 0 ≤ 1-p by linarith)
  nlinarith [mul_nonneg a (show 0 ≤ 1-2*p by linarith)]

theorem miss_lower {C : ℝ} (a : 0 ≤ p) (b : p ≤ 1/2) (c : 0 < C) (S : Finset V) :
    1 - (p/C)*S.card ≤ Real.exp (2*C) * missing p S := by
  by_cases h : p*S.card ≤ C
  · have low : Real.exp (-2*C) ≤ missing p S := by
      apply le_trans _ (pow_le_pow_left₀ (Real.exp_pos _).le (strong a b) S.card)
      rw [← Real.exp_nat_mul,Real.exp_le_exp]
      linarith
    have l := mul_le_mul_of_nonneg_left low (Real.exp_pos (2*C)).le
    rw [← Real.exp_add,show 2*C + -2*C = 0 by ring,Real.exp_zero] at l
    exact le_trans (sub_le_self _ (by positivity)) l
  · have big : 1 ≤ (p/C)*S.card := by
      rw [div_mul_eq_mul_div,le_div_iff₀ c,one_mul]
      exact le_of_not_ge h
    exact le_trans (sub_nonpos.mpr big)
      (mul_nonneg (Real.exp_pos _).le (pow_nonneg (show 0 ≤ 1-p by linarith) _))

end Erdos917.Draw
