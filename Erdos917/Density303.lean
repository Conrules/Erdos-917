import Erdos917.Cases3940Total

/-!
# A six-critical density bound of 0.303

Matched vertices, internal degrees and disjoint classes outside
a greedy triangle give additional inequalities. The certificate
checks 1,198 branches. The gap to one quarter is 0.053.
-/

namespace Erdos917
open SimpleGraph

universe u

theorem triangle_303 : ScreenedTriangleCost.{u} 0.394 :=
  Accounts.refined_program_cost Slots.Certificate3940.result (by norm_num) (by norm_num) (by norm_num)

theorem Screened.arcs_606 {V : Type*} [Fintype V] {G F : SimpleGraph V}
    (scr : Screened G F) (crit : EdgeCritical G 5) (big : 60 ≤ (Fintype.card V : ℝ)) :
    ((arcs F).card : ℝ) ≤ 0.606 * (Fintype.card V : ℝ)^2 + 4 * Fintype.card V := by
  have raw := triangle_303.arcs (by norm_num) scr crit big
  linarith only [raw]

/-- This version allows isolated vertices. -/
theorem density_303 {ε : ℝ} (he : 0 < ε) :
    ∃ N : ℕ, ∀ {V : Type*} [Fintype V], N ≤ Fintype.card V →
      ∀ {G : SimpleGraph V} [DecidableRel G.Adj], EdgeCritical G 5 →
        (G.edgeFinset.card : ℝ) < (0.303 + ε) * Fintype.card V ^ 2 :=
  triangle_303.density (by norm_num) (by norm_num) he

/-- The formulation with the vertex and edge conditions of problem 917. -/
theorem strict_density_303 {ε : ℝ} (he : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      StrictCritical G 6 → (G.edgeFinset.card : ℝ) < (0.303 + ε) * n ^ 2 :=
  triangle_303.strict (by norm_num) (by norm_num) he

end Erdos917
