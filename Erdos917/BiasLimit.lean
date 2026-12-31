import Erdos917.BiasThreshold

/-!
# Quarter density when the sixth power of the matching number is little-o of n^3 log n
-/

namespace Erdos917.Bias
open Finset SimpleGraph
open scoped Classical

noncomputable section

open Charge

open Real Filter Avoiding EdgeRows Rooted
open Selector (depth reach depth_pos reach_one reach_wide)

variable {A : ∀ n : ℕ, SimpleGraph (Fin n)} {b : ∀ n : ℕ, Finset (Fin n)}
  {r s : ℕ → ℕ} {K : ℕ → ℝ} {ε : ℝ}

/-- The power formulation avoids fractional powers of logarithms at small orders. -/
theorem cube_root (crit : ∀ᶠ n in atTop, EdgeCritical (A n) 5)
    (high : ∀ᶠ n in atTop, MatchingBound (A n) (s n))
    (small : ∀ η : ℝ, 0 < η → ∀ᶠ n : ℕ in atTop, (s n:ℝ)^6 ≤ η*(n:ℝ)^3*log n)
    (he : 0 < ε) :
    ∀ᶠ n in atTop, ((A n).edgeSet.ncard:ℝ) < (1/4+ε)*(n:ℝ)^2 := by
  have pos := depth_pos he
  have rp := rate_pos (reach_one he)
  let C := rate (reach ε)*30^6
  have cp : 0 < C := by unfold C; positivity
  obtain ⟨N,hn⟩ := exists_nat_gt (1/depth ε)
  obtain ⟨M,hm⟩ := exists_nat_gt (exp (rate (reach ε)))
  filter_upwards [crit,high,small (1/C) (by positivity),eventually_ge_atTop N,
    eventually_ge_atTop M] with n c h f big huge
  have size : 1 < depth ε*n := by
    rw [mul_comm]
    exact (div_lt_iff₀ pos).mp (hn.trans_le (Nat.cast_le.mpr big))
  have grow : rate (reach ε) ≤ log n := by
    have g := hm.trans_le (Nat.cast_le.mpr huge)
    have np := (exp_pos _).trans g
    rw [← exp_le_exp,exp_log np]
    exact g.le
  have valid : rate (reach ε)*(30*(s n:ℝ))^6 ≤ (n:ℝ)^3*log n := by
    calc
      _ = C*(s n:ℝ)^6 := by unfold C; ring
      _ ≤ C*(1/C*(n:ℝ)^3*log n) := mul_le_mul_of_nonneg_left f cp.le
      _ = _ := by field_simp
  have bound := finite c h he (by rwa [Fintype.card_fin]) (by rwa [Fintype.card_fin])
    (by rwa [Fintype.card_fin])
  rwa [edgeFinset_card,Set.fintypeCard_eq_ncard,Fintype.card_fin] at bound

end

end Erdos917.Bias
