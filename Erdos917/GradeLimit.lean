import Erdos917.GradeRatio
import Erdos917.GradeConverge

/-!
# An asymptotic bound in terms of the two witness ratios
-/

namespace Erdos917.ColumnElim
open Finset Module Submodule
open scoped Classical

open Filter Topology

variable {x P Q : ℝ}
  {a b p j n m E : ℕ → ℕ}

/-- Both shores can have different growth rates. The private sets
are negligible compared with the size of their respective shore. -/
theorem price_limit
    (valid : ∀ᶠ i in atTop, 0 < a i ∧ 0 < b i ∧ E i ≤ a i * b i ∧
      PriceTest (a i) (b i) (p i) (j i) (n i) (m i) (E i))
    (density : Tendsto (fun i => E i / ((a i:ℝ) * b i)) atTop (𝓝 x))
    (left : Tendsto (fun i => p i / (a i:ℝ)) atTop (𝓝 P))
    (right : Tendsto (fun i => j i / (b i:ℝ)) atTop (𝓝 Q))
    (short : Tendsto (fun i => ((n i:ℝ)+1) / a i) atTop (𝓝 0))
    (small : Tendsto (fun i => m i / (b i:ℝ)) atTop (𝓝 0)) :
    x^2 ≤ P*(1-x)*(x+Q) := by
  have nx : 0 ≤ x := ge_of_tendsto' density fun _ => by positivity
  rcases eq_or_lt_of_le nx with z|pos
  · have np : 0 ≤ P := ge_of_tendsto' left fun _ => by positivity
    have nq : 0 ≤ Q := ge_of_tendsto' right fun _ => by positivity
    rw [← z]
    simpa using mul_nonneg np nq
  apply pair_end
  intro g hg
  have netLim : Tendsto (fun i => net (E i / ((a i:ℝ) * b i))
      (((n i:ℝ)+1) / a i) g) atTop (𝓝 x) := by
    unfold net
    simpa only [mul_zero, sub_zero] using
      density.sub (short.const_mul (4*((g:ℝ)+1)))
  have fee : Tendsto (fun i => 2*(g:ℝ)^3*(m i / (b i:ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using small.const_mul (2*(g:ℝ)^3)
  apply le_of_tendsto_of_tendsto (netLim.pow 2)
    (pair_limit (t := 1/g) netLim left right tendsto_const_nhds fee)
  filter_upwards [valid, netLim.eventually_const_lt pos] with i h hpos
  exact normalized_test h.1 h.2.1 hg h.2.2.1 h.2.2.2 hpos

theorem equal_ratios
    (valid : ∀ᶠ i in atTop, 0 < a i ∧ 0 < b i ∧ E i ≤ a i * b i ∧
      PriceTest (a i) (b i) (p i) (j i) (n i) (m i) (E i))
    (density : Tendsto (fun i => E i / ((a i:ℝ) * b i)) atTop (𝓝 x))
    (left : Tendsto (fun i => p i / (a i:ℝ)) atTop (𝓝 1))
    (right : Tendsto (fun i => j i / (b i:ℝ)) atTop (𝓝 1))
    (short : Tendsto (fun i => ((n i:ℝ)+1) / a i) atTop (𝓝 0))
    (small : Tendsto (fun i => m i / (b i:ℝ)) atTop (𝓝 0)) :
    x ≤ Real.sqrt (1/2) := by
  have k := price_limit valid density left right short small
  have nx : 0 ≤ x := ge_of_tendsto' density fun _ => by positivity
  exact (Real.le_sqrt nx (by norm_num : (0:ℝ) ≤ 1/2)).mpr (by linarith only [k])


end Erdos917.ColumnElim
