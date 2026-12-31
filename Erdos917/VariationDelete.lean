import Erdos917.VariationPass

/-!
# A quadratic matching product and the logarithmic ratio after vertex deletion
-/

namespace Erdos917.Variation
open Finset SimpleGraph
open scoped Classical

noncomputable section

open Charge

open Real Filter Avoiding EdgeRows Rooted
open Selector (depth reach depth_pos reach_one reach_wide)

variable {A : ∀ n : ℕ, SimpleGraph (Fin n)} {b : ∀ n : ℕ, Finset (Fin n)}
  {r s : ℕ → ℕ} {K : ℕ → ℝ} {ε : ℝ}

theorem eventually_pass {L : ℝ} (one : 1 ≤ L)
    (scale : ∀ᶠ n : ℕ in atTop, 1 ≤ K n ∧ (n:ℝ) ≤ (K n)^2)
    (narrow : ∀ η : ℝ, 0 < η → ∀ᶠ n : ℕ in atTop, K n ≤ η*n)
    (product : ∀ η : ℝ, 0 < η → ∀ᶠ n : ℕ in atTop,
      ((r n:ℝ)*K n)^2*(1+log (log (n/K n))) ≤ η*(n:ℝ)^2*log (n/K n)) :
    ∀ᶠ n : ℕ in atTop, Pass n L (30*(r n:ℝ)) (K n) := by
  have pp := zero_lt_one.trans_le (price_one one)
  let C := price L*30^2
  have cp : 0 < C := by unfold C; positivity
  filter_upwards [scale,narrow (1/exp (4*(price L)^2)) (by positivity),
    product (1/C) (by positivity),eventually_gt_atTop 0] with n h na small nz
  have pos : 0 < K n := zero_lt_one.trans_le h.1
  have np : (0:ℝ) < n := Nat.cast_pos.mpr nz
  apply pass_product one np (by positivity) h.1 h.2
  · have t := (le_div_iff₀ (exp_pos (4*(price L)^2))).mp (show K n ≤ (n:ℝ)/exp (4*(price L)^2) by
      simpa only [div_eq_mul_inv,one_mul,mul_comm] using na)
    rw [← exp_le_exp,exp_log (by positivity)]
    rw [le_div_iff₀ pos,mul_comm]
    exact t
  have u := mul_le_mul_of_nonneg_left small cp.le
  calc
    _ = C*(((r n:ℝ)*K n)^2*(1+log (log (n/K n)))) := by unfold C; ring
    _ ≤ C*(1/C*(n:ℝ)^2*log (n/K n)) := u
    _ = _ := by field_simp

/-- K can use the original graph while r only controls the graph after deletion. -/
theorem with_exceptions (crit : ∀ᶠ n : ℕ in atTop, EdgeCritical (A n) 5)
    (low : ∀ᶠ n : ℕ in atTop, MatchingBound (without (A n) (b n)) (r n))
    (high : ∀ᶠ n : ℕ in atTop, MatchingBound (A n) (s n))
    (few : ∀ η : ℝ, 0 < η → ∀ᶠ n : ℕ in atTop, ((b n).card:ℝ) ≤ η*n)
    (width : ∀ᶠ n : ℕ in atTop, 30*(s n:ℝ) ≤ K n)
    (scale : ∀ᶠ n : ℕ in atTop, 1 ≤ K n ∧ (n:ℝ) ≤ (K n)^2)
    (narrow : ∀ η : ℝ, 0 < η → ∀ᶠ n : ℕ in atTop, K n ≤ η*n)
    (product : ∀ η : ℝ, 0 < η → ∀ᶠ n : ℕ in atTop,
      ((r n:ℝ)*K n)^2*(1+log (log (n/K n))) ≤ η*(n:ℝ)^2*log (n/K n))
    (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ((A n).edgeSet.ncard:ℝ) < (1/4+ε)*(n:ℝ)^2 := by
  have pos := depth_pos he
  obtain ⟨N,hn⟩ := exists_nat_gt (1/depth ε)
  filter_upwards [crit,low,high,width,few (depth ε/2) (by positivity),
    eventually_pass (reach_one he) scale narrow product,eventually_ge_atTop N]
    with n c l h w f u big
  have size : 1 < depth ε*n := by
    rw [mul_comm]
    exact (div_lt_iff₀ pos).mp (hn.trans_le (Nat.cast_le.mpr big))
  have bnd : 2*((b n).card:ℝ) ≤ depth ε*n := by linarith only [f]
  have bound := upper_edge c l h he (δ:=depth ε) rfl (by rwa [Fintype.card_fin])
    (by rwa [Fintype.card_fin]) (reach_one he) (reach_wide he) w (by rwa [Fintype.card_fin])
  rwa [edgeFinset_card,Set.fintypeCard_eq_ncard,Fintype.card_fin] at bound

end

end Erdos917.Variation
