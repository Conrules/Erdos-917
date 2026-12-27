import Erdos917.Cases3949Total
import Erdos917.CertifiedRate

/-!
# A six-critical density bound of 0.30255

The uniform triangle gap of 0.769 is used to count missing pairs
and to charge edges after a matching. The certificate
checks 6,906 branches. The gap to one quarter is 0.05255.
-/

namespace Erdos917
open SimpleGraph

universe u

theorem triangle_30255 : LargeTriangleCost.{u} 0.3949 :=
  certified_cost_769 Slots.Certificate3949.result
    Slots.Certificate3949.small (by norm_num) (by norm_num) (by norm_num)

theorem Screened.arcs_6051 {V : Type*} [Fintype V] {G F : SimpleGraph V}
    (scr : Screened G F) (crit : EdgeCritical G 5) (big : 2000000 ≤ (Fintype.card V : ℝ)) :
    ((arcs F).card : ℝ) ≤ 0.6051 * (Fintype.card V : ℝ)^2 + 4 * Fintype.card V := by
  have raw := triangle_30255.arcs (by norm_num) scr crit big
  linarith only [raw]

/-- This version allows isolated vertices. -/
theorem density_30255 {ε : ℝ} (he : 0 < ε) :
    ∃ N : ℕ, ∀ {V : Type*} [Fintype V], N ≤ Fintype.card V →
      ∀ {G : SimpleGraph V} [DecidableRel G.Adj], EdgeCritical G 5 →
        (G.edgeFinset.card : ℝ) < (0.30255 + ε) * Fintype.card V ^ 2 :=
  triangle_30255.density (by norm_num) (by norm_num) he

/-- The formulation with the vertex and edge conditions of problem 917. -/
theorem strict_density_30255 {ε : ℝ} (he : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      StrictCritical G 6 → (G.edgeFinset.card : ℝ) < (0.30255 + ε) * n ^ 2 :=
  triangle_30255.strict (by norm_num) (by norm_num) he

end Erdos917
