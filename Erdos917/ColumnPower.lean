import Erdos917.ColumnScale
import Erdos917.ColumnMany

/-!
# The fourth power test with fitted incidences removed
-/

namespace Erdos917.ColumnElim
open Finset Module Submodule
open scoped Classical

open SimpleGraph Real Filter Avoiding Rooted TraceFit

variable {A : ∀ n : ℕ, SimpleGraph (Fin n)}
  {D : ∀ n : ℕ, Finset (Fin n)} {m t : ℕ → ℕ} {ε : ℝ}

/-- The order and the residual bound enter this condition. The full
induced matching number does not enter it. -/
def Fourth (m : ℕ → ℕ) : Prop :=
  ∀ η : ℝ, 0 < η → ∀ᶠ n : ℕ in atTop,
    (m n:ℝ)^4 * log (log n) ≤ η*(n:ℝ)^2*log n

theorem Fourth.aux (small : Fourth m) :
    ∀ η : ℝ, 0 < η → ∀ᶠ n : ℕ in atTop,
      (m n:ℝ)^4 * (1+log (log n)) ≤ η*(n:ℝ)^2*log n := by
  intro η hp
  obtain ⟨N,hN⟩ := exists_nat_gt (exp (exp 1))
  filter_upwards [small (η/2) (by positivity),eventually_ge_atTop N] with n f big
  have g := hN.trans_le (Nat.cast_le.mpr big)
  have pos := (exp_pos _).trans g
  have u : exp 1 < log n := (lt_log_iff_exp_lt pos).mpr g
  have v : 1 < log (log n) := (lt_log_iff_exp_lt ((exp_pos _).trans u)).mpr u
  linarith only [f,mul_le_mul_of_nonneg_left v.le (by positivity : 0 ≤ (m n:ℝ)^4)]

theorem Fourth.sublinear (small : Fourth m) (η : ℝ) (p : 0 < η) :
    ∀ᶠ n : ℕ in atTop, (m n:ℝ) ≤ η*n := by
  obtain ⟨N,hN⟩ := exists_nat_gt (exp (exp 1))
  filter_upwards [small (η^4) (by positivity), eventually_ge_atTop N] with n f big
  have g := hN.trans_le (Nat.cast_le.mpr big)
  have pos := (exp_pos _).trans g
  have u : exp 1 < log n := (lt_log_iff_exp_lt pos).mpr g
  have v : 1 < log (log n) := (lt_log_iff_exp_lt ((exp_pos _).trans u)).mpr u
  have e : log n ≤ (n:ℝ)^2 := by
    nlinarith only [Real.log_le_sub_one_of_pos pos, sq_nonneg ((n:ℝ)-1/2)]
  have le : (m n:ℝ)^4 ≤ (η*n)^4 := by
    linarith only [f,mul_le_mul_of_nonneg_left v.le (by positivity : 0 ≤ (m n:ℝ)^4),
      mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ η^4*(n:ℝ)^2)]
  exact le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) (by positivity) le

theorem fourth_limit (crit : ∀ᶠ n in atTop, EdgeCritical (A n) 5)
    (budget : ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, (t n:ℝ) ≤ η*n)
    (small : Fourth m) (res : ∀ᶠ n in atTop, Reduced (A n) univ (t n) (m n))
    (he : 0 < ε) :
    ∀ᶠ n in atTop, ((A n).edgeSet.ncard:ℝ) < (1/4+ε)*(n:ℝ)^2 := by
  let δ := (ε/18)^3/6
  have pos : 0 < δ := by unfold δ; positivity
  let L := max 1 (2/δ)
  have hL : 1 ≤ L := le_max_left _ _
  have wide : 2 ≤ L*δ := (div_le_iff₀ pos).mp (le_max_right _ _)
  have rp := zero_lt_one.trans_le (Variation.rate_one hL)
  obtain ⟨k,hk⟩ := exists_nat_gt (8/δ)
  have big := ((div_lt_iff₀ pos).mp hk).le
  have kp : 0 < k := Nat.cast_pos.mp (lt_trans (by positivity) hk)
  obtain ⟨N,hn⟩ := exists_nat_gt (1/δ)
  obtain ⟨M,hm⟩ := exists_nat_gt (exp (4*(Variation.rate L)^2))
  filter_upwards [crit,res,budget δ pos,budget (δ/(8*((k:ℝ)+2))) (by positivity),
    small.sublinear (δ/8) (by positivity),small.aux (1/Variation.rate L) (by positivity),
    eventually_ge_atTop N, eventually_ge_atTop M, eventually_ge_atTop 1]
    with n c h b a ms f huge top nz
  have size : 1 < δ*n := by
    rw [mul_comm]
    exact (div_lt_iff₀ pos).mp (hn.trans_le (Nat.cast_le.mpr huge))
  have grow : 4*(Variation.rate L)^2 ≤ log n := by
    have g := hm.trans_le (Nat.cast_le.mpr top)
    rw [← exp_le_exp,exp_log ((exp_pos _).trans g)]
    exact g.le
  have test : Variation.rate L*(m n:ℝ)^4*(1+log (log n)) ≤ (n:ℝ)^2*log n := by
    have use := mul_le_mul_of_nonneg_left f rp.le
    rw [← mul_assoc, ← mul_assoc, ← mul_assoc, mul_one_div_cancel rp.ne', one_mul] at use
    exact use
  have pass := Variation.diagonal (show (1:ℝ) ≤ n by exact_mod_cast nz)
    (Nat.cast_nonneg _) hL grow test
  have extra : 2*((k:ℝ)+2)*t n + m n + m n ≤ δ/2*n := by
    have le := mul_le_mul_of_nonneg_left a (show 0 ≤ 2*((k:ℝ)+2) by positivity)
    have eq : 2*((k:ℝ)+2)*(δ/(8*((k:ℝ)+2))*n) = δ/4*n := by
      have pn : (k:ℝ)+2 ≠ 0 := by positivity
      field_simp
      ring
    rw [eq] at le
    linarith only [ms,le]
  have bound := varying_upper c h he (δ := δ) rfl (by rwa [Fintype.card_fin])
    (by rwa [Fintype.card_fin]) kp big hL wide (K := max (√(n:ℝ)) (m n))
    (le_max_right _ _) (by rwa [Fintype.card_fin]) (by rwa [Fintype.card_fin])
  rwa [edgeFinset_card, Set.fintypeCard_eq_ncard, Fintype.card_fin] at bound

end Erdos917.ColumnElim
