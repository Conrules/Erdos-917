import Erdos917.Extremal
import Erdos917.Density3035

/-!
# The extremal density after the four-clique estimate

The same coefficient applies to the extremal function with both
criticality conditions and to the upper estimate allowing isolates.
-/

namespace Erdos917
open SimpleGraph Filter
open scoped Classical

theorem strictUpper_3035 : StrictUpper 0.3035 := by
  intro ε he
  obtain ⟨N,h⟩ := strict_density_3035 he
  refine eventually_atTop.mpr ⟨N,fun n hn G g => ?_⟩
  have raw := h n hn G g
  rwa [edgeFinset_card,Set.fintypeCard_eq_ncard] at raw

theorem sixDensity_bounds_3035 :
    1/4 ≤ liminf sixDensity atTop ∧
    liminf sixDensity atTop ≤ limsup sixDensity atTop ∧
    limsup sixDensity atTop ≤ 0.3035 := by
  have lb : IsBoundedUnder (· ≥ ·) atTop sixDensity :=
    ⟨0,(density_lower_eventually (by norm_num : (0:ℝ) < 1/4)).mono (fun _ h => h.le)⟩
  have ub : IsBoundedUnder (· ≤ ·) atTop sixDensity :=
    ⟨1,(strictUpper_iff.mp strictUpper_3035 1 (by norm_num)).mono (fun _ h => h.le)⟩
  exact ⟨(le_liminf_iff ub.isCoboundedUnder_ge lb).mpr (fun _ h => density_lower_eventually h),
    liminf_le_limsup ub lb,
    (limsup_le_iff lb.isCoboundedUnder_le ub).mpr (strictUpper_iff.mp strictUpper_3035)⟩

end Erdos917
