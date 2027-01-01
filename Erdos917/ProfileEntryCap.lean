import Erdos917.ProfileChordProduct

/-!
# A product bound when every row meets the same cap
-/

namespace Erdos917.Profile
open Finset
open scoped Classical

variable {ι κ : Type*} {A : Finset ι} {T : Finset κ}
  {m t q H b k z s u L X Y p d E R J α D c : ℝ}
  {w f g h v : ι → ℝ} {ω a : κ → ℝ} {row : κ → ι}

theorem bounded_row_mass (pos : ∀ x ∈ A, 0 ≤ w x) (unit : ∑ x ∈ A, w x = 1)
    (pq : 0 ≤ q) (pd : 0 ≤ d) (top : d ≤ 1) (enough : q*d ≤ H)
    (rows : ∀ x ∈ A, f x ≤ d) (total : ∑ x ∈ A, w x*h x ≤ E)
    (loss : ∀ x ∈ A, (H-q*f x)*(1-f x) ≤ g x+H*h x) :
    (H-q*d)*(1-d)-H*E ≤ ∑ x ∈ A, w x*g x := by
  have ph : 0 ≤ H := (mul_nonneg pq pd).trans enough
  have one (x : ι) (hx : x ∈ A) :
      w x*((H-q*d)*(1-d)) ≤ w x*g x+H*(w x*h x) := by
    have l : (H-q*d)*(1-d) ≤ (H-q*f x)*(1-f x) :=
      mul_le_mul (sub_le_sub_left (mul_le_mul_of_nonneg_left (rows x hx) pq) _)
        (sub_le_sub_left (rows x hx) _) (sub_nonneg.mpr top)
        (sub_nonneg.mpr ((mul_le_mul_of_nonneg_left (rows x hx) pq).trans enough))
    linarith only [mul_le_mul_of_nonneg_left (l.trans (loss x hx)) (pos x hx)]
  have e := sum_le_sum one
  rw [←sum_mul,sum_add_distrib,←mul_sum,unit] at e
  linarith only [e,mul_le_mul_of_nonneg_left total ph]

theorem bounded_entry_sum (pos : ∀ e ∈ T, 0 ≤ ω e)
    (low : ∀ e ∈ T, 0 ≤ a e) (high : ∀ e ∈ T, a e ≤ 1) (hs : 0 ≤ s) :
    (2*s-s^2)*(∑ e ∈ T, ω e*a e) ≤
      ∑ e ∈ T, ω e*(2*s*Real.sqrt (a e)-s^2*a e) := by
  rw [mul_sum]
  apply sum_le_sum
  intro e em
  have b : a e ≤ Real.sqrt (a e) :=
    Real.le_sqrt_of_sq_le (by nlinarith only [mul_le_mul_of_nonneg_left (high e em) (low e em)])
  linarith only [mul_le_mul_of_nonneg_left b (mul_nonneg hs (pos e em))]

theorem EntryPrice.bounded_rows (test : EntryPrice A T row w f ω a α X Y z d 1)
    (pos : ∀ x ∈ A, 0 ≤ w x) (unit : ∑ x ∈ A, w x = 1)
    (pq : 0 ≤ q) (pd : 0 ≤ d) (top : d ≤ 1) (enough : q*d ≤ H)
    (rows : ∀ x ∈ A, f x ≤ d) (total : ∑ x ∈ A, w x*h x ≤ E)
    (loss : ∀ x ∈ A, (H-q*f x)*(1-f x) ≤ g x+H*h x)
    (sum : ∑ x ∈ A, w x*g x ≤ ∑ e ∈ T, ω e*a e)
    (ep : ∀ e ∈ T, 0 ≤ ω e) (low : ∀ e ∈ T, 0 ≤ a e)
    (high : ∀ e ∈ T, a e ≤ 1)
    (pa : 0 ≤ α) (px : 0 ≤ X) (py : 0 ≤ Y) (pz : 0 ≤ z)
    (defL : L = max 0 ((H-q*d)*(1-d)-H*E)) :
    α*L^2 ≤ (d*X+z)*(Y+L) := by
  have big := (bounded_row_mass pos unit pq pd top enough rows total loss).trans sum
  have val := test (fun _ => 1) (fun _ _ => zero_le_one) (fun _ _ => le_rfl)
    (fun x hx => by simpa using rows x hx)
  rw [defL]
  refine price_product pa (by positivity) py (le_refl 1) (by simpa only [one_mul] using big) ?_
  intro s hs ls
  have res := val s hs ls
  simp only [mul_one,unit] at res
  rw [mul_assoc α,mul_one]
  exact (mul_le_mul_of_nonneg_left (bounded_entry_sum ep low high hs) pa).trans res

end Erdos917.Profile
