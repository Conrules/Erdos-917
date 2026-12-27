import Erdos917.RateTransfer
import Erdos917.Triangle769

/-!
# A certificate interface at the uniform rate of 769 thousandths
-/

namespace Erdos917
open SimpleGraph Slots Slots.Expanded

universe u

theorem triangleRate_769 {W : Type u} [Fintype W] {G F : SimpleGraph W}
    (crit : EdgeCritical G 5) (scr : Screened G F)
    (low : totalCost F 4 < 0.3949*(Fintype.card W : ℝ)^2) :
    TriangleRate F 769 := by
  intro a b c p t hp
  have h := t.cost_gap_769 crit scr low hp
  push_cast
  linarith only [h]

theorem certified_cost_769 {prices : LinkedPrices} {ks : List (ℕ × ℕ)} {k : ℕ} {D : ℝ}
    (proof : Expanded.Proves (rateCapped 769 prices ks) k)
    (small : ∀ j ∈ prices.links, j ≤ 64)
    (lo : 0.3 ≤ D) (hi : D ≤ 0.3949) (coef : 10000*D ≤ (k : ℝ)) :
    LargeTriangleCost.{u} D :=
  Accounts.rate_capped_program_cost triangleRate_769 proof small lo hi coef

end Erdos917