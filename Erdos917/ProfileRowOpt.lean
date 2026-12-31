import Erdos917.ProfileRowAverage

/-!
# Optimizing the right price in a weighted deletion rectangle
-/

namespace Erdos917.Profile
open Finset
open scoped Classical

variable {ι : Type*} {A : Finset ι}
  {m t q H b k z s u L X Y p d E B R J α : ℝ}
  {w f g h v : ι → ℝ}

theorem price_product (pos : 0 ≤ α) (px : 0 ≤ X) (py : 0 ≤ Y)
    (big : 1 ≤ R) (mass : R * L ≤ J)
    (line : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → α*(2*s-s^2)*J ≤ X+α*s^2*R*Y) :
    α*(max 0 L)^2 ≤ X*(Y+max 0 L) := by
  by_cases h : L ≤ 0
  · rw [max_eq_left h,zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero]
    exact mul_nonneg px py
  have hy : 0 < Y+L := add_pos_of_nonneg_of_pos py (lt_of_not_ge h)
  have hp := lt_of_not_ge h
  rw [max_eq_right hp.le]
  let z := L/(Y+L)
  have pz : 0 ≤ z := div_nonneg hp.le hy.le
  have sz : z ≤ 1 := (div_le_one hy).mpr (by linarith)
  have gain : 0 ≤ 2*z-z^2 := by nlinarith
  have val := (mul_le_mul_of_nonneg_left mass (mul_nonneg pos gain)).trans (line z pz sz)
  have eq : α*(2*z-z^2)*(R*L) - α*z^2*R*Y = α*L^2*R/(Y+L) := by
    dsimp [z]
    field_simp
    ring
  have go : α*L^2*R ≤ X*(Y+L) := (div_le_iff₀ hy).mp (by linarith only [eq,val])
  exact (le_mul_of_one_le_right (by positivity) big).trans go

def WeightedRowTest (A : Finset ι) (w f g : ι → ℝ) (α q X Y d u E : ℝ) : Prop :=
  ∀ (v : ι → ℝ), (∀ x ∈ A, 0 ≤ v x) → (∀ x ∈ A, v x ≤ u) →
    (∀ x ∈ A, v x * f x ≤ d) →
    ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
      α*(2*s-s^2)*(∑ x ∈ A, w x*v x*g x) ≤
      (d*q*X+E)+α*s^2*(∑ x ∈ A, w x*v x)*Y

theorem WeightedRowTest.product (pos : ∀ x ∈ A, 0 ≤ w x) (unit : ∑ x ∈ A, w x = 1)
    (hk : 0 < k) (hm : 0 < m) (a : m ≤ H) (l : m ≤ q)
    (hb : (1+k)^2 ≤ 4*k*b) (pa : 0 ≤ α) (px : 0 ≤ X) (py : 0 ≤ Y) (pz : 0 ≤ z)
    (rows : ∀ x ∈ A, 0 ≤ f x) (mean : ∑ x ∈ A, w x*f x ≤ m)
    (err : ∀ x ∈ A, 0 ≤ h x) (total : ∑ x ∈ A, w x*h x ≤ E)
    (loss : ∀ x ∈ A, rowBase H q (f x) ≤ g x+H*h x)
    (test : WeightedRowTest A w f g α q X Y (b*m) (1+k) z) :
    α*(max 0 ((H-m)*(q-m)-(1+k)*H*E))^2 ≤
      (b*m*q*X+z)*(Y+max 0 ((H-m)*(q-m)-(1+k)*H*E)) := by
  have pb : 0 ≤ b := nonneg_of_mul_nonneg_right ((sq_nonneg _).trans hb) (by positivity)
  have pq := hm.trans_le l
  exact price_product pa (by positivity) py (slope_mass pos unit hk.le hm mean)
    (slope_average pos unit hk.le hm a l rows mean err total loss)
    (test (fun x => rowSlope k m (f x)) (fun _ _ => slope_nonneg _ _ _)
      (fun x hx => slope_bound hk.le hm (rows x hx))
      (fun x hx => slope_cap hk hm (rows x hx) hb))

end Erdos917.Profile
