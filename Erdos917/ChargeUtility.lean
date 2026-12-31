import Erdos917.ChargeLaw

/-!
# A continuous vertex potential and the cost of conditioning
-/

namespace Erdos917.Charge
open Finset SimpleGraph
open scoped Classical

noncomputable section

variable {a b w P : ℝ}

def utility (a b w : ℝ) : ℝ := w*(1-Real.log (1+w/a)/b)

theorem utility_zero (a b : ℝ) : utility a b 0 = 0 := by simp [utility]

theorem utility_upper (ha : 0 < a) (hb : 0 < b) (hw : 0 ≤ w) :
    utility a b w ≤ w := by
  have hn : 0 ≤ Real.log (1+w/a) :=
    Real.log_nonneg (le_add_of_nonneg_right (by positivity))
  exact mul_le_of_le_one_right hw (sub_le_self _ (div_nonneg hn hb.le))

theorem utility_cap (ha : 0 < a) (hb : 0 < b) (hw : 0 < w) (h : 0 ≤ utility a b w) :
    w ≤ a*Real.exp b := by
  have pos : 0 < 1+w/a := by positivity
  have ln : Real.log (1+w/a) ≤ b := by
    have k : 0 ≤ 1-Real.log (1+w/a)/b := nonneg_of_mul_nonneg_right h hw
    exact (div_le_one hb).mp (sub_nonneg.mp k)
  rw [mul_comm,← div_le_iff₀ ha]
  exact (le_add_of_nonneg_left zero_le_one).trans ((Real.log_le_iff_le_exp pos).mp ln)

theorem utility_start (ha : 0 < a) (hb : 100 ≤ b) :
    7/8*a ≤ utility a b a := by
  have l : Real.log (1+a/a) ≤ 1 := by
    rw [div_self ha.ne']
    linarith only [Real.log_le_sub_one_of_pos (show (0:ℝ) < 1+1 by norm_num)]
  have ub : Real.log (1+a/a)/b ≤ 1/8 := (div_le_iff₀ (by linarith : 0 < b)).mpr
    (by linarith)
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (by linarith) ha.le

theorem utility_restore (ha : 0 < a) (hb : 0 < b) (hw : 0 ≤ w)
    (lo : 1/2 ≤ P) (hi : P ≤ 1) :
    utility a b w - 2/b*w*(1-P) ≤ P*utility a b (w/P) := by
  have hp : 0 < P := by linarith
  have z : 0 < 1+w/a := by positivity
  have bound : 1+w/P/a ≤ (1+w/a)/P := by field_simp; nlinarith
  have h := Real.log_le_log (by positivity) bound
  rw [Real.log_div z.ne' hp.ne'] at h
  have h' := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv] at h'
  have last : P⁻¹-1 ≤ 2*(1-P) := by
    rw [← one_div]
    have u : 1/P ≤ 2*(1-P)+1 := (div_le_iff₀ hp).mpr (by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr lo)])
    linarith
  have step : w*Real.log (1+w/P/a) ≤ w*(Real.log (1+w/a)+2*(1-P)) :=
    mul_le_mul_of_nonneg_left (by linarith only [h,h',last]) hw
  unfold utility
  rw [← mul_assoc,mul_div_cancel₀ _ hp.ne']
  generalize Real.log (1+w/P/a) = u, Real.log (1+w/a) = v at step ⊢
  field_simp
  linarith only [step]

theorem utility_cont {X : Type*} [TopologicalSpace X] {f : X → ℝ} {s : Set X}
    (ha : 0 < a) (b : ℝ) (hf : ContinuousOn f s) (non : ∀ x ∈ s, 0 ≤ f x) :
    ContinuousOn (fun x => utility a b (f x)) s := by
  have h : ContinuousOn (fun x => 1+f x/a) s :=
    continuousOn_const.add (hf.div_const _)
  have n (x) (hx : x ∈ s) : 1+f x/a ≠ 0 := by have := non x hx; positivity
  exact hf.mul (continuousOn_const.sub ((h.log n).div_const _))

end

end Erdos917.Charge
