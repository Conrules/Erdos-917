import Erdos917.DrawAsymmetric
import Erdos917.DrawLimit

/-!
# A product condition interpolating between the two matching obstructions
-/

namespace Erdos917.Draw
open Finset SimpleGraph
open scoped Classical

open EdgeRows Rooted Avoiding Filter Real

variable {A : ∀ n : ℕ, SimpleGraph (Fin n)} {b : ∀ n : ℕ, Finset (Fin n)}
  {r s : ℕ → ℕ} {ε : ℝ}


theorem variable_product (crit : ∀ᶠ n in atTop, EdgeCritical (A n) 5)
    (low : ∀ᶠ n in atTop, MatchingBound (without (A n) (b n)) (r n))
    (high : ∀ᶠ n in atTop, MatchingBound (A n) (s n))
    (fit : ∀ᶠ n in atTop, r n ≤ s n ∧ s n ≤ n)
    (few : ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, ((b n).card:ℝ) ≤ η*n)
    (product : ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop,
      (r n:ℝ)*s n ≤ η*n*log (spread n (s n)))
    (he : 0 < ε) :
    ∀ᶠ n in atTop, ((A n).edgeSet.ncard:ℝ) < (1/4+ε)*(n:ℝ)^2 := by
  apply with_exceptions crit low high few _ he
  intro d dp
  filter_upwards [eventual_pass dp,fit,
    product (allowance d/900) (div_pos (allowance_pos dp) (by norm_num))] with n h w bound
  exact h _ _ w.1 w.2 bound

theorem spread_large (sub : ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, (s n:ℝ) ≤ η*n)
    (L : ℝ) :
    ∀ᶠ n : ℕ in atTop, L ≤ log (spread n (s n)) := by
  have lim : Tendsto (fun n : ℕ => log (n:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨N,hn⟩ := exists_nat_gt (2*exp L)
  filter_upwards [sub (1/(2*exp L)) (by positivity),eventually_ge_atTop N,
    lim.eventually (eventually_ge_atTop (exp L))] with n small ge l
  have big : 2*exp L < n := hn.trans_le (Nat.cast_le.mpr ge)
  rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ (by positivity)] at small
  have ma : exp L ≤ (n:ℝ)/(1+s n) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have lo : exp L ≤ spread n (s n) :=
    le_min l (by linarith only [ma])
  exact (le_log_iff_exp_le ((exp_pos L).trans_le lo)).mpr lo

theorem bounded_product (crit : ∀ᶠ n in atTop, EdgeCritical (A n) 5)
    (low : ∀ᶠ n in atTop, MatchingBound (without (A n) (b n)) (r n))
    (high : ∀ᶠ n in atTop, MatchingBound (A n) (s n))
    (le : ∀ᶠ n in atTop, r n ≤ s n)
    (few : ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, ((b n).card:ℝ) ≤ η*n)
    (sub : ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, (s n:ℝ) ≤ η*n)
    {K : ℝ} (prod : ∀ᶠ n in atTop, (r n:ℝ)*s n ≤ K*n)
    (he : 0 < ε) :
    ∀ᶠ n in atTop, ((A n).edgeSet.ncard:ℝ) < (1/4+ε)*(n:ℝ)^2 := by
  have fit : ∀ᶠ n in atTop, r n ≤ s n ∧ s n ≤ n := by
    filter_upwards [le,sub 1 (by norm_num)] with n l h
    rw [one_mul] at h
    exact ⟨l,Nat.cast_le.mp h⟩
  apply variable_product crit low high fit few _ he
  intro η hp
  filter_upwards [prod,spread_large sub (K/η)] with n p h
  rw [div_le_iff₀ hp] at h
  linarith only [p,mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α:=ℝ) n)]

end Erdos917.Draw
