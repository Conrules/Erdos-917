import Erdos917.Cases3930Total

/-!
# A six-critical density bound of 0.3035

Counting forced colors from both singleton and three-label targets
gives an additional estimate on every retained four-clique. Its
contribution on the common neighborhood is used in 1,205 cases.
The gap between this coefficient and one quarter is 0.0535.
-/

namespace Erdos917
open SimpleGraph

universe u

theorem triangle_3035 : ScreenedTriangleCost.{u} 0.393 :=
  Accounts.chain_program_cost Slots.Certificate3930.result (by norm_num) (by norm_num) (by norm_num)

theorem Screened.arcs_607 {V : Type*} [Fintype V] {G F : SimpleGraph V}
    (scr : Screened G F) (crit : EdgeCritical G 5) (big : 60 ≤ (Fintype.card V : ℝ)) :
    ((arcs F).card : ℝ) ≤ 0.607 * (Fintype.card V : ℝ)^2 + 4 * Fintype.card V := by
  have raw := triangle_3035.arcs (by norm_num) scr crit big
  linarith only [raw]

/-- This version allows isolated vertices. -/
theorem density_3035 {ε : ℝ} (he : 0 < ε) :
    ∃ N : ℕ, ∀ {V : Type*} [Fintype V], N ≤ Fintype.card V →
      ∀ {G : SimpleGraph V} [DecidableRel G.Adj], EdgeCritical G 5 →
        (G.edgeFinset.card : ℝ) < (0.3035 + ε) * Fintype.card V ^ 2 :=
  triangle_3035.density (by norm_num) (by norm_num) he

/-- The formulation with the vertex and edge conditions of problem 917. -/
theorem strict_density_3035 {ε : ℝ} (he : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      StrictCritical G 6 → (G.edgeFinset.card : ℝ) < (0.3035 + ε) * n ^ 2 :=
  triangle_3035.strict (by norm_num) (by norm_num) he

end Erdos917
