import Erdos917.CostTransfer
/-!
# A six-critical density bound of 0.3178

Using external witnesses and the opposite endpoint bound
gives a finite estimate for the retained graph. The coefficient
for the original graph remains above one quarter.
-/

namespace Erdos917
open SimpleGraph

universe u

theorem triangle_3178 : CostOnTriangles.{u} 0.3644 := by
  intro V _ G F a b c h crit nar le pos
  exact exterior_bound pos (cost_pos F (by norm_num) a).le (h.first b) h.bc_cost h.room
    h.base (h.strong crit nar le) h.shore_nonnegative (thresholds_lower F a b c)
    (h.exterior_combined crit nar le)

theorem Narrow.arcs_6356 {V : Type*} [Fintype V] {G F : SimpleGraph V}
    (nar : Narrow G F) (crit : EdgeCritical G 5) (le : F ≤ G) :
    ((arcs F).card : ℝ) ≤ 0.6356 * (Fintype.card V : ℝ)^2 + 4 * Fintype.card V := by
  have raw := triangle_3178.arcs (by norm_num) nar crit le
  linarith only [raw]

/-- This version allows isolated vertices. -/
theorem density_3178 {ε : ℝ} (he : 0 < ε) :
    ∃ N : ℕ, ∀ {V : Type*} [Fintype V], N ≤ Fintype.card V →
      ∀ {G : SimpleGraph V} [DecidableRel G.Adj], EdgeCritical G 5 →
        (G.edgeFinset.card : ℝ) < (0.3178 + ε) * Fintype.card V ^ 2 :=
  triangle_3178.density (by norm_num) (by norm_num) he

/-- The formulation with the vertex and edge conditions of problem 917. -/
theorem strict_density_3178 {ε : ℝ} (he : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      StrictCritical G 6 → (G.edgeFinset.card : ℝ) < (0.3178 + ε) * n ^ 2 :=
  triangle_3178.strict (by norm_num) (by norm_num) he

end Erdos917
