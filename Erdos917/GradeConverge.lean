import Erdos917.GradeUnits

/-!
# Two continuous limits for the certificate prices
-/

namespace Erdos917.ColumnElim
open Finset Module Submodule
open scoped Classical

open Filter Topology

variable {x P Q : ℝ}

theorem pair_limit {u p q z r : ℕ → ℝ} {t s : ℝ}
    (hu : Tendsto u atTop (𝓝 x))
    (hp : Tendsto p atTop (𝓝 P)) (hq : Tendsto q atTop (𝓝 Q))
    (hz : Tendsto z atTop (𝓝 t)) (hr : Tendsto r atTop (𝓝 s)) :
    Tendsto (fun i => pricePair (u i) (p i) (q i) (z i) (r i))
      atTop (𝓝 (pricePair x P Q t s)) := by
  unfold pricePair
  have one : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  exact ((hu.mul hz).add (((one.add hz).mul hp).mul (one.sub hu))).mul
    (((one.add hz).mul hu).add (((one.add hz).pow 2).mul (hq.add hr)))

theorem pair_end
    (h : ∀ g : ℕ, 1 ≤ g → x^2 ≤ pricePair x P Q (1/g) 0) :
    x^2 ≤ P*(1-x)*(x+Q) := by
  have lim := pair_limit (x := x) (P := P) (Q := Q) (s := 0)
    tendsto_const_nhds tendsto_const_nhds tendsto_const_nhds
    tendsto_one_div_atTop_nhds_zero_nat tendsto_const_nhds
  have k : x^2 ≤ pricePair x P Q 0 0 := by
    apply le_of_tendsto_of_tendsto tendsto_const_nhds lim
    filter_upwards [eventually_ge_atTop 1] with g hg
    exact h g hg
  simpa [pricePair] using k


end Erdos917.ColumnElim
