import Erdos917.SixMaximum
import Erdos917.Density304
import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent

/-!
# The extremal density in problem 917(ii)

The sequence of strict extremal numbers is defined on all orders.
The two parities give the same asymptotic lower bound. The desired
equivalence is reduced to just the upper estimate on strict graphs.
-/

namespace Erdos917
open SimpleGraph Filter Asymptotics
open scoped Classical Topology

noncomputable def sixDensity (n : ℕ) : ℝ := sixMaximum n / (n : ℝ)^2

theorem density_lower_eventually {c : ℝ} (hc : c < 1/4) :
    ∀ᶠ n in atTop, c < sixDensity n := by
  have pos : 0 < 1 - 4*c := by linarith
  obtain ⟨k,hk⟩ := exists_nat_gt (6/(1-4*c))
  filter_upwards [eventually_ge_atTop k, eventually_ge_atTop 11] with n kn hn
  have p : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have margin := (div_lt_iff₀ pos).mp (hk.trans_le (Nat.cast_le.mpr kn))
  have bound : (n : ℝ)^2 + 57 ≤ 4 * sixMaximum n + 6*n := by exact_mod_cast maximum_lower hn
  unfold sixDensity
  apply (lt_div_iff₀ (sq_pos_of_pos p)).mpr
  linarith only [bound,mul_lt_mul_of_pos_right margin p]

/-- The epsilon formulation of the upper bound on all strict graphs. -/
def StrictUpper (c : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin n),
    StrictCritical G 6 → (G.edgeSet.ncard : ℝ) < (c+ε)*(n:ℝ)^2

theorem strictUpper_iff {c : ℝ} :
    StrictUpper c ↔ ∀ y > c, ∀ᶠ n in atTop, sixDensity n < y := by
  constructor
  · intro h y hy
    filter_upwards [h (y-c) (by linarith),eventually_ge_atTop 11] with n h hn
    obtain ⟨G,g,count⟩ := maximum_attained hn
    have p : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    unfold sixDensity
    rw [← count,div_lt_iff₀ (sq_pos_of_pos p)]
    simpa using h G g
  intro h ε he
  filter_upwards [h (c+ε) (by linarith),eventually_gt_atTop 0] with n h hn
  intro G g
  have p : (0:ℝ) < n := by exact_mod_cast hn
  exact lt_of_le_of_lt (Nat.cast_le.mpr (le_sixMaximum g))
    ((div_lt_iff₀ (sq_pos_of_pos p)).mp h)

theorem strictUpper_304 : StrictUpper 0.304 := by
  intro ε he
  obtain ⟨N,h⟩ := strict_density_304 he
  refine eventually_atTop.mpr ⟨N,fun n hn G g => ?_⟩
  have raw := h n hn G g
  rwa [edgeFinset_card,Set.fintypeCard_eq_ncard] at raw

theorem sixDensity_bounds :
    1/4 ≤ liminf sixDensity atTop ∧
    liminf sixDensity atTop ≤ limsup sixDensity atTop ∧
    limsup sixDensity atTop ≤ 0.304 := by
  have lb : IsBoundedUnder (· ≥ ·) atTop sixDensity :=
    ⟨0,(density_lower_eventually (by norm_num : (0:ℝ) < 1/4)).mono (fun _ h => h.le)⟩
  have ub : IsBoundedUnder (· ≤ ·) atTop sixDensity :=
    ⟨1,(strictUpper_iff.mp strictUpper_304 1 (by norm_num)).mono (fun _ h => h.le)⟩
  exact ⟨(le_liminf_iff ub.isCoboundedUnder_ge lb).mpr (fun _ h => density_lower_eventually h),
    liminf_le_limsup ub lb,
    (limsup_le_iff lb.isCoboundedUnder_le ub).mpr (strictUpper_iff.mp strictUpper_304)⟩

/-- This is the target asymptotic equivalence for the six-color part. -/
def SixAsymptotic : Prop :=
  (fun n : ℕ => (sixMaximum n : ℝ)) ~[atTop] (fun n : ℕ => (n : ℝ)^2 / 4)

theorem asymptotic_iff_upper (f : ℕ → ℕ) (le : ∀ n, sixMaximum n ≤ f n) :
    ((fun n : ℕ => (f n : ℝ)) ~[atTop] (fun n : ℕ => (n : ℝ)^2 / 4)) ↔
      ∀ y > (1/4:ℝ), ∀ᶠ n : ℕ in atTop, (f n : ℝ) / (n : ℝ)^2 < y := by
  have nz : ∀ᶠ n : ℕ in atTop, (n : ℝ)^2/4 ≠ 0 := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    have : (0:ℝ) < n := by exact_mod_cast hn
    positivity
  have ratio : ((fun n : ℕ => (f n : ℝ)) / (fun n : ℕ => (n : ℝ)^2/4)) =
      fun n => 4 * ((f n : ℝ) / (n : ℝ)^2) := by
    funext n
    simp only [Pi.div_apply,div_div_eq_mul_div]
    ring
  rw [isEquivalent_iff_tendsto_one nz,ratio,tendsto_order]
  constructor
  · rintro ⟨_,h⟩ y hy
    filter_upwards [h (4*y) (by linarith)] with n hn
    linarith
  intro h
  constructor
  · intro y hy
    filter_upwards [density_lower_eventually (show y/4 < 1/4 by linarith)] with n hn
    have raw : sixDensity n ≤ (f n : ℝ) / (n : ℝ)^2 :=
      div_le_div_of_nonneg_right (Nat.cast_le.mpr (le n)) (sq_nonneg _)
    linarith
  intro y hy
  filter_upwards [h (y/4) (by linarith)] with n hn
  linarith

theorem sixAsymptotic_iff : SixAsymptotic ↔ StrictUpper (1/4) :=
  (asymptotic_iff_upper sixMaximum (fun _ => le_rfl)).trans strictUpper_iff.symm

end Erdos917