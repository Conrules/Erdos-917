import Erdos917.RunningMaximum
import Erdos917.Density303

/-!
# The extremal density with the refined matching estimates

The same coefficient applies to the extremal function with both
criticality conditions and to the upper estimate allowing isolates.
-/

namespace Erdos917
open SimpleGraph Filter
open scoped Classical

theorem strictUpper_303 : StrictUpper 0.303 := by
  intro ε he
  obtain ⟨N,h⟩ := strict_density_303 he
  refine eventually_atTop.mpr ⟨N,fun n hn G g => ?_⟩
  have raw := h n hn G g
  rwa [edgeFinset_card,Set.fintypeCard_eq_ncard] at raw

theorem sixDensity_bounds_303 :
    1/4 ≤ liminf sixDensity atTop ∧
    liminf sixDensity atTop ≤ limsup sixDensity atTop ∧
    limsup sixDensity atTop ≤ 0.303 := by
  have lb : IsBoundedUnder (· ≥ ·) atTop sixDensity :=
    ⟨0,(density_lower_eventually (by norm_num : (0:ℝ) < 1/4)).mono (fun _ h => h.le)⟩
  have ub : IsBoundedUnder (· ≤ ·) atTop sixDensity :=
    ⟨1,(strictUpper_iff.mp strictUpper_303 1 (by norm_num)).mono (fun _ h => h.le)⟩
  exact ⟨(le_liminf_iff ub.isCoboundedUnder_ge lb).mpr (fun _ h => density_lower_eventually h),
    liminf_le_limsup ub lb,
    (limsup_le_iff lb.isCoboundedUnder_le ub).mpr (strictUpper_iff.mp strictUpper_303)⟩

noncomputable def edgeDensity (n : ℕ) := (edgeMaximum n : ℝ) / (n : ℝ)^2

theorem sixDensity_le_edgeDensity (n : ℕ) : sixDensity n ≤ edgeDensity n :=
  div_le_div_of_nonneg_right (Nat.cast_le.mpr (strict_le_running (le_refl n))) (sq_nonneg _)

theorem edgeDensity_bounds_303 :
    1/4 ≤ liminf edgeDensity atTop ∧
    liminf edgeDensity atTop ≤ limsup edgeDensity atTop ∧
    limsup edgeDensity atTop ≤ 0.303 := by
  have lower (a : ℝ) (ha : a < 1/4) : ∀ᶠ n in atTop, a < edgeDensity n :=
    (density_lower_eventually ha).mono (fun n h => h.trans_le (sixDensity_le_edgeDensity n))
  have upper := (running_upper_iff (show (0 : ℝ) ≤ 0.303 by norm_num)).mp strictUpper_303
  have lb : IsBoundedUnder (· ≥ ·) atTop edgeDensity :=
    ⟨0,(lower 0 (by norm_num)).mono (fun _ h => h.le)⟩
  have ub : IsBoundedUnder (· ≤ ·) atTop edgeDensity :=
    ⟨1,(upper 1 (by norm_num)).mono (fun _ h => h.le)⟩
  exact ⟨(le_liminf_iff ub.isCoboundedUnder_ge lb).mpr lower,
    liminf_le_limsup ub lb,(limsup_le_iff lb.isCoboundedUnder_le ub).mpr upper⟩

end Erdos917
