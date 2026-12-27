import Erdos917.Cases3910Total

/-!
# A six-critical density bound of 0.3045

The 475 checked cases use the common-neighborhood bound on
original edges, the external private matching and the weighted
count of same-colored witnesses. The gap to one quarter is 0.0545.
-/

namespace Erdos917
open SimpleGraph

universe u

theorem triangle_3045 : ScreenedTriangleCost.{u} 0.391 :=
  Accounts.joint_program_cost Slots.Certificate3910.result (by norm_num) (by norm_num) (by norm_num)

theorem Screened.arcs_609 {V : Type*} [Fintype V] {G F : SimpleGraph V}
    (scr : Screened G F) (crit : EdgeCritical G 5) (big : 60 ≤ (Fintype.card V : ℝ)) :
    ((arcs F).card : ℝ) ≤ 0.609 * (Fintype.card V : ℝ)^2 + 4 * Fintype.card V := by
  have raw := triangle_3045.arcs (by norm_num) scr crit big
  linarith only [raw]

/-- This version allows isolated vertices. -/
theorem density_3045 {ε : ℝ} (he : 0 < ε) :
    ∃ N : ℕ, ∀ {V : Type*} [Fintype V], N ≤ Fintype.card V →
      ∀ {G : SimpleGraph V} [DecidableRel G.Adj], EdgeCritical G 5 →
        (G.edgeFinset.card : ℝ) < (0.3045 + ε) * Fintype.card V ^ 2 :=
  triangle_3045.density (by norm_num) (by norm_num) he

/-- The formulation with the vertex and edge conditions of problem 917. -/
theorem strict_density_3045 {ε : ℝ} (he : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      StrictCritical G 6 → (G.edgeFinset.card : ℝ) < (0.3045 + ε) * n ^ 2 :=
  triangle_3045.strict (by norm_num) (by norm_num) he

end Erdos917
