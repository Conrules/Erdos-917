import Erdos917.DrawSelect

/-!
# A deterministic alternative for a family of conflict sets
-/

namespace Erdos917.Draw
open Finset SimpleGraph
open scoped Classical

variable {V I : Type*} [Fintype V] [Fintype I] {x : V} {p C : ℝ} {W : Finset V}


theorem averaged (a : 0 ≤ p) (b : p ≤ 1/2) (c : 0 < C) (A : V → I → Finset V)
    {m : ℝ} (small : ∀ f, ((chosen W A f).card:ℝ) ≤ m) (out : ∀ x ∈ W, ∀ i, x ∉ A x i) :
    W.card * (p*(Fintype.card I:ℝ)^2) ≤ m * (Fintype.card I:ℝ)^2 +
      p*(2*(Fintype.card I:ℝ)*(p/C)) * (∑ x ∈ W, degree (A x)) +
      Real.exp (4*C) * (W.card * (p * Fintype.card I) + p^2 * ∑ x ∈ W, repeatCost (A x)) := by
  have all := sum_le_sum (s := W) fun x hx => single a b c (A x) (out x hx)
  simp only [sum_add_distrib,← sum_mul,← mul_sum,sum_const,nsmul_eq_mul] at all
  rw [mul_assoc (W.card:ℝ) p,mul_assoc (W.card:ℝ) p] at all
  apply all.trans
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right
    (wins_le a (by linarith) A small) (sq_nonneg _)) le_rfl) le_rfl

theorem clear_factors {t m z L d e : ℝ} (c : 0 < C) (pos : 0 < m)
    (time : 4*L ≤ t) (ht : 0 ≤ t) (large : 4*m ≤ z) (eq : p = 2*m/z)
    (ineq : z * (p*t^2) ≤ m * t^2 + p*(2*t*(p/C))*d + L*(z*(p*t)+p^2*e)) :
    C*t^2*z^2 ≤ 16*t*m*d + 8*C*L*m*e := by
  have zp : 0 < z := by linarith
  subst p
  have h : 2*C*m*t^2*z^2 ≤ C*m*t^2*z^2 + 8*t*m^2*d +
      2*C*m*t*L*z^2 + 4*C*L*m^2*e := by
    field_simp at ineq
    linarith only [mul_le_mul_of_nonneg_left ineq pos.le]
  apply le_of_mul_le_mul_left _ pos
  linarith only [h,mul_le_mul_of_nonneg_left time (show 0 ≤ C*m*t*z^2 by positivity)]

theorem menu (c : 0 < C) {m : ℝ} (pos : 0 < m) (time : 4*Real.exp (4*C) ≤ Fintype.card I)
    (A : V → I → Finset V) (small : ∀ f, ((chosen W A f).card:ℝ) ≤ m)
    (out : ∀ x ∈ W, ∀ i, x ∉ A x i) :
    C*(Fintype.card I:ℝ)^2*(W.card:ℝ)^2 ≤ 16*C*(Fintype.card I:ℝ)^2*m^2 +
      16*(Fintype.card I:ℝ)*m*(∑ x ∈ W, degree (A x)) +
      8*C*Real.exp (4*C)*m*(∑ x ∈ W, repeatCost (A x)) := by
  by_cases large : 4*m ≤ W.card
  · have zp : 0 < (W.card:ℝ) := by linarith
    have b : 2*m / W.card ≤ 1/2 := by rw [div_le_iff₀ zp]; linarith
    have h := clear_factors c pos time (Nat.cast_nonneg _) large rfl
      (averaged (by positivity) b c A small out)
    linarith only [h,show 0 ≤ C*(Fintype.card I:ℝ)^2*m^2 by positivity]
  have h : (W.card:ℝ)^2 ≤ (4*m)^2 := pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith) _
  have d : 0 ≤ ∑ x ∈ W, degree (A x) :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => Nat.cast_nonneg _
  have e : 0 ≤ ∑ x ∈ W, repeatCost (A x) := by
    refine sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => ?_
    split <;> positivity
  apply le_trans _ (le_add_of_nonneg_right (by positivity))
  apply le_trans _ (le_add_of_nonneg_right (by positivity))
  linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ C*(Fintype.card I:ℝ)^2 by positivity)]

end Erdos917.Draw
