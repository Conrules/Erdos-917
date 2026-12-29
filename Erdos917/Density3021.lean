import Erdos917.Cases3958Total
import Erdos917.Triangle776

/-!
# A six-critical density bound of 0.3021

The uniform triangle gap of 0.776 is used to count missing pairs
and to charge edges after a matching. The greedy triangle certificate
also accounts for representatives and private witnesses. The gap to one quarter is 0.0521.
-/

namespace Erdos917
open SimpleGraph

universe u

theorem triangle_3021 : LargeTriangleCost.{u} 0.3958 :=
  Accounts.witness_program_cost triangleRate_776 Slots.Certificate3958.result
    (by decide) Slots.Certificate3958.small (by norm_num) (by norm_num) (by norm_num)

theorem Screened.arcs_6042 {V : Type*} [Fintype V] {G F : SimpleGraph V}
    (scr : Screened G F) (crit : EdgeCritical G 5) (big : 2000000 ≤ (Fintype.card V : ℝ)) :
    ((arcs F).card : ℝ) ≤ 0.6042 * (Fintype.card V : ℝ)^2 + 4 * Fintype.card V := by
  have raw := LargeTriangleCost.arcs triangle_3021 (by norm_num) scr crit big
  linarith only [raw]

/-- This version allows isolated vertices. -/
theorem density_3021 {ε : ℝ} (he : 0 < ε) :
    ∃ N : ℕ, ∀ {V : Type*} [Fintype V], N ≤ Fintype.card V →
      ∀ {G : SimpleGraph V} [DecidableRel G.Adj], EdgeCritical G 5 →
        (G.edgeFinset.card : ℝ) < (0.3021 + ε) * Fintype.card V ^ 2 :=
  LargeTriangleCost.density triangle_3021 (by norm_num) (by norm_num) he

/-- The formulation with the vertex and edge conditions of problem 917. -/
theorem strict_density_3021 {ε : ℝ} (he : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      StrictCritical G 6 → (G.edgeFinset.card : ℝ) < (0.3021 + ε) * n ^ 2 :=
  LargeTriangleCost.strict triangle_3021 (by norm_num) (by norm_num) he

end Erdos917
