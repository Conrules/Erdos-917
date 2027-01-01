import Erdos917.ProfileChordTangent

/-!
# Summing the weighted chord with one loss budget
-/

namespace Erdos917.Profile
open Finset
open scoped Classical

variable {ι κ : Type*} {A : Finset ι} {T : Finset κ}
  {m t q H b k z s u L X Y p d E R J α D c : ℝ}
  {w f g h v : ι → ℝ} {ω a : κ → ℝ} {row : κ → ι}

theorem chord_average (pos : ∀ x ∈ A, 0 ≤ w x) (unit : ∑ x ∈ A, w x = 1)
    (hk : 0 ≤ k) (hm : 0 < m) (steep : (1+k)*m ≤ k)
    (pq : 0 ≤ q) (enough : q*m ≤ H) (small : m < 1)
    (top : ∀ x ∈ A, f x ≤ 1)
    (rows : ∀ x ∈ A, 0 ≤ f x) (mean : ∑ x ∈ A, w x*f x ≤ m)
    (err : ∀ x ∈ A, 0 ≤ h x) (total : ∑ x ∈ A, w x*h x ≤ E)
    (loss : ∀ x ∈ A, (H-q*f x)*(1-f x) ≤ g x+H*h x) :
    (∑ x ∈ A, w x*rowSlope k m (f x))*((H-q*m)*rootWeight m-(1+k)*H*E) ≤
      ∑ x ∈ A, w x*chordWeight k m (f x)*g x := by
  have u : ∀ x ∈ A,
      w x*rowSlope k m (f x)*((H-q*m)*rootWeight m) -
        (chordRate H q m)*(w x*f x-w x*m) - (1+k)*H*(w x*h x) ≤
      w x*chordWeight k m (f x)*g x := by
    intro x hx
    have val := mul_le_mul_of_nonneg_left
      (chord_minorant hk hm steep (rows x hx) (top x hx) small pq enough (err x hx) (loss x hx)) (pos x hx)
    linarith only [val]
  have d := sum_le_sum u
  rw [sum_sub_distrib,sum_sub_distrib,←sum_mul,←mul_sum,←mul_sum,
      sum_sub_distrib,←sum_mul,unit] at d
  have pE : 0 ≤ E := (sum_nonneg fun x hx => mul_nonneg (pos x hx) (err x hx)).trans total
  have pH := (mul_nonneg pq hm.le).trans enough
  have big := mul_le_mul_of_nonneg_right (slope_mass pos unit hk hm mean)
    (show 0 ≤ (1+k)*H*E by positivity)
  have cent := mul_nonpos_of_nonneg_of_nonpos (chord_rate pq enough)
    (sub_nonpos.mpr mean)
  have fee := mul_le_mul_of_nonneg_left total (show 0 ≤ (1+k)*H by positivity)
  linarith only [d,big,cent,fee]


theorem chord_total (hk : 0 ≤ k) (hm : 0 < m) (steep : (1+k)*m ≤ k)
    (into : ∀ e ∈ T, row e ∈ A) (pos : ∀ e ∈ T, 0 ≤ ω e)
    (rows : ∀ x ∈ A, 0 ≤ f x) (low : ∀ e ∈ T, 0 ≤ a e)
    (high : ∀ e ∈ T, a e ≤ 1-f (row e)) (hs : 0 ≤ s) :
    (2*s-s^2)*(∑ e ∈ T, ω e*chordWeight k m (f (row e))*a e) ≤
      ∑ e ∈ T, ω e*rowSlope k m (f (row e))*(2*s*Real.sqrt (a e)-s^2*a e) := by
  rw [mul_sum]
  apply sum_le_sum
  intro e em
  have u := chord_entry hk hm steep (rows _ (into e em)) (low e em) (high e em) hs
  linarith only [mul_le_mul_of_nonneg_left u (pos e em)]

end Erdos917.Profile
