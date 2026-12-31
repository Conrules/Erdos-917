import Erdos917.GradeBoth
import Erdos917.GradeLimit

/-!
# One density and two orientations of the same rectangle
-/

namespace Erdos917.ColumnElim
open Finset Module Submodule
open scoped Classical

open Filter Topology

variable {x P Q : ℝ}
  {a b p j n m E : ℕ → ℕ}

theorem drop_one_ratio (small : Tendsto (fun i => ((m i:ℝ)+1) / b i) atTop (𝓝 0)) :
    Tendsto (fun i => m i / (b i:ℝ)) atTop (𝓝 0) := by
  apply squeeze_zero (fun i => by positivity) _ small
  intro i
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

/-- A pair of inequalities on any simultaneous limit of the marked
density and the two ratios of witnesses to vertices. -/
theorem both_limits
    (valid : ∀ᶠ i in atTop, 0 < a i ∧ 0 < b i ∧ BothPrices (a i) (b i) (p i) (j i) (n i) (m i) (E i))
    (density : Tendsto (fun i => E i / ((a i:ℝ) * b i)) atTop (𝓝 x))
    (left : Tendsto (fun i => p i / (a i:ℝ)) atTop (𝓝 P))
    (right : Tendsto (fun i => j i / (b i:ℝ)) atTop (𝓝 Q))
    (short : Tendsto (fun i => ((n i:ℝ)+1) / a i) atTop (𝓝 0))
    (small : Tendsto (fun i => ((m i:ℝ)+1) / b i) atTop (𝓝 0)) :
    x^2 ≤ P*(1-x)*(x+Q) ∧ x^2 ≤ Q*(1-x)*(x+P) := by
  constructor
  · apply price_limit _ density left right short (drop_one_ratio small)
    filter_upwards [valid] with i h
    exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1⟩
  · have swap : Tendsto (fun i => E i / ((b i:ℝ) * a i)) atTop (𝓝 x) := by
      simpa only [mul_comm] using density
    apply price_limit _ swap right left small (drop_one_ratio short)
    filter_upwards [valid] with i h
    exact ⟨h.2.1,h.1,by rw [Nat.mul_comm]; exact h.2.2.1,h.2.2.2.2⟩


end Erdos917.ColumnElim
