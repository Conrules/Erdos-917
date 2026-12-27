import Erdos917.Cases3945Total

/-!
# A six-critical density bound of 0.30275

Private edges, matched vertices and truncated counts of missing
pairs give additional inequalities. The certificate
checks 6,141 branches. The gap to one quarter is 0.05275.
-/

namespace Erdos917
open SimpleGraph

universe u

theorem triangle_30275 : LargeTriangleCost.{u} 0.3945 :=
  Accounts.capped_program_cost Slots.Certificate3945.result
    Slots.Certificate3945.small (by norm_num) (by norm_num) (by norm_num)

theorem Screened.arcs_6055 {V : Type*} [Fintype V] {G F : SimpleGraph V}
    (scr : Screened G F) (crit : EdgeCritical G 5) (big : 2000000 ≤ (Fintype.card V : ℝ)) :
    ((arcs F).card : ℝ) ≤ 0.6055 * (Fintype.card V : ℝ)^2 + 4 * Fintype.card V := by
  have raw := triangle_30275.arcs (by norm_num) scr crit big
  linarith only [raw]

/-- This version allows isolated vertices. -/
theorem density_30275 {ε : ℝ} (he : 0 < ε) :
    ∃ N : ℕ, ∀ {V : Type*} [Fintype V], N ≤ Fintype.card V →
      ∀ {G : SimpleGraph V} [DecidableRel G.Adj], EdgeCritical G 5 →
        (G.edgeFinset.card : ℝ) < (0.30275 + ε) * Fintype.card V ^ 2 :=
  triangle_30275.density (by norm_num) (by norm_num) he

/-- The formulation with the vertex and edge conditions of problem 917. -/
theorem strict_density_30275 {ε : ℝ} (he : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      StrictCritical G 6 → (G.edgeFinset.card : ℝ) < (0.30275 + ε) * n ^ 2 :=
  triangle_30275.strict (by norm_num) (by norm_num) he

end Erdos917
