import Erdos917.CoupledTransfer
import Erdos917.MarkedTransfer
import Erdos917.Cases3850Total
/-!
# A six-critical density bound of 0.3075

Marked edge deletions give four more quadratic inequalities.
Checking 122 cases gives a finite estimate for the retained graph. The coefficient
for the original graph remains above one quarter.
-/

namespace Erdos917
open SimpleGraph

universe u

theorem triangle_3075 : CoupledTriangleCost.{u} 0.385 :=
  Accounts.marked_program_cost Slots.Certificate3850.result (by norm_num) (by norm_num) (by norm_num)

theorem Coupled.arcs_615 {V : Type*} [Fintype V] {G F : SimpleGraph V}
    (pair : Coupled G F) (crit : EdgeCritical G 5) (le : F ≤ G) :
    ((arcs F).card : ℝ) ≤ 0.615 * (Fintype.card V : ℝ)^2 + 4 * Fintype.card V := by
  have raw := triangle_3075.arcs (by norm_num) pair crit le
  linarith only [raw]

/-- This version allows isolated vertices. -/
theorem density_3075 {ε : ℝ} (he : 0 < ε) :
    ∃ N : ℕ, ∀ {V : Type*} [Fintype V], N ≤ Fintype.card V →
      ∀ {G : SimpleGraph V} [DecidableRel G.Adj], EdgeCritical G 5 →
        (G.edgeFinset.card : ℝ) < (0.3075 + ε) * Fintype.card V ^ 2 :=
  triangle_3075.density (by norm_num) (by norm_num) he

/-- The formulation with the vertex and edge conditions of problem 917. -/
theorem strict_density_3075 {ε : ℝ} (he : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      StrictCritical G 6 → (G.edgeFinset.card : ℝ) < (0.3075 + ε) * n ^ 2 :=
  triangle_3075.strict (by norm_num) (by norm_num) he

end Erdos917
