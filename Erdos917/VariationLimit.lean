import Erdos917.VariationThreshold

/-!
# The quarter bound with a fourth power and a logarithmic ratio
-/

namespace Erdos917.Variation
open Finset SimpleGraph
open scoped Classical

noncomputable section

open Charge

open Real Filter Avoiding EdgeRows Rooted
open Selector (depth reach depth_pos reach_one)

variable {A : ∀ n : ℕ, SimpleGraph (Fin n)} {b : ∀ n : ℕ, Finset (Fin n)}
  {r s : ℕ → ℕ} {K : ℕ → ℝ} {ε : ℝ}

/-- The power formulation avoids fractional powers of logarithms at small orders. -/
theorem log_ratio (crit : ∀ᶠ n in atTop, EdgeCritical (A n) 5)
    (high : ∀ᶠ n in atTop, MatchingBound (A n) (s n))
    (small : ∀ η : ℝ, 0 < η → ∀ᶠ n : ℕ in atTop, (s n:ℝ)^4*(1+log (log n)) ≤ η*(n:ℝ)^2*log n)
    (he : 0 < ε) :
    ∀ᶠ n in atTop, ((A n).edgeSet.ncard:ℝ) < (1/4+ε)*(n:ℝ)^2 := by
  have pos := depth_pos he
  have rp := zero_lt_one.trans_le (rate_one (reach_one he))
  let C := rate (reach ε)*30^4
  have cp : 0 < C := by unfold C; positivity
  obtain ⟨N,hn⟩ := exists_nat_gt (1/depth ε)
  obtain ⟨M,hm⟩ := exists_nat_gt (exp (4*(rate (reach ε))^2))
  filter_upwards [crit,high,small (1/C) (by positivity),eventually_ge_atTop N,
    eventually_ge_atTop M] with n c h f big huge
  have size : 1 < depth ε*n := by
    rw [mul_comm]
    exact (div_lt_iff₀ pos).mp (hn.trans_le (Nat.cast_le.mpr big))
  have grow : 4*(rate (reach ε))^2 ≤ log n := by
    have g := hm.trans_le (Nat.cast_le.mpr huge)
    have np := (exp_pos _).trans g
    rw [← exp_le_exp,exp_log np]
    exact g.le
  have valid : rate (reach ε)*(30*(s n:ℝ))^4*(1+log (log n)) ≤ (n:ℝ)^2*log n := by
    calc
      _ = C*((s n:ℝ)^4*(1+log (log n))) := by unfold C; ring
      _ ≤ C*(1/C*(n:ℝ)^2*log n) := mul_le_mul_of_nonneg_left f cp.le
      _ = _ := by field_simp
  have bound := finite c h he (by rwa [Fintype.card_fin]) (by rwa [Fintype.card_fin])
    (by rwa [Fintype.card_fin])
  rwa [edgeFinset_card,Set.fintypeCard_eq_ncard,Fintype.card_fin] at bound

theorem fourth_power (crit : ∀ᶠ n in atTop, EdgeCritical (A n) 5)
    (high : ∀ᶠ n in atTop, MatchingBound (A n) (s n))
    (small : ∀ η : ℝ, 0 < η → ∀ᶠ n : ℕ in atTop,
      (s n:ℝ)^4*log (log n) ≤ η*(n:ℝ)^2*log n)
    (he : 0 < ε) :
    ∀ᶠ n in atTop, ((A n).edgeSet.ncard:ℝ) < (1/4+ε)*(n:ℝ)^2 := by
  apply log_ratio crit high _ he
  intro η hp
  obtain ⟨N,hN⟩ := exists_nat_gt (exp (exp 1))
  filter_upwards [small (η/2) (by positivity),eventually_ge_atTop N] with n f big
  have g := hN.trans_le (Nat.cast_le.mpr big)
  have pos := (exp_pos _).trans g
  have u : exp 1 < log n := (lt_log_iff_exp_lt pos).mpr g
  have v : 1 < log (log n) := (lt_log_iff_exp_lt ((exp_pos _).trans u)).mpr u
  linarith only [f,mul_le_mul_of_nonneg_left v.le (by positivity : 0 ≤ (s n:ℝ)^4)]

end

end Erdos917.Variation
