import Erdos917.Cases3920Total

/-!
# A six-critical density bound of 0.304

Every retained triangle satisfies a lower bound on the sum of
its shifted costs. Applied to the opposite single-anchor class,
this gives the additional inequalities in the 3117 checked cases.
The gap between this coefficient and one quarter is 0.054.
-/

namespace Erdos917
open SimpleGraph

universe u

theorem triangle_304 : ScreenedTriangleCost.{u} 0.392 :=
  Accounts.fan_program_cost Slots.Certificate3920.result (by norm_num) (by norm_num) (by norm_num)

theorem Screened.arcs_608 {V : Type*} [Fintype V] {G F : SimpleGraph V}
    (scr : Screened G F) (crit : EdgeCritical G 5) (big : 60 ≤ (Fintype.card V : ℝ)) :
    ((arcs F).card : ℝ) ≤ 0.608 * (Fintype.card V : ℝ)^2 + 4 * Fintype.card V := by
  have raw := triangle_304.arcs (by norm_num) scr crit big
  linarith only [raw]

/-- This version allows isolated vertices. -/
theorem density_304 {ε : ℝ} (he : 0 < ε) :
    ∃ N : ℕ, ∀ {V : Type*} [Fintype V], N ≤ Fintype.card V →
      ∀ {G : SimpleGraph V} [DecidableRel G.Adj], EdgeCritical G 5 →
        (G.edgeFinset.card : ℝ) < (0.304 + ε) * Fintype.card V ^ 2 :=
  triangle_304.density (by norm_num) (by norm_num) he

/-- The formulation with the vertex and edge conditions of problem 917. -/
theorem strict_density_304 {ε : ℝ} (he : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      StrictCritical G 6 → (G.edgeFinset.card : ℝ) < (0.304 + ε) * n ^ 2 :=
  triangle_304.strict (by norm_num) (by norm_num) he

end Erdos917
