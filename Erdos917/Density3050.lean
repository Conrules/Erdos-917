import Erdos917.CoupledTransfer
import Erdos917.ContactTransfer
import Erdos917.Cases3900Total
/-!
# A six-critical density bound of 0.305

The shared color of two families of private witnesses supplies
an extra quadratic estimate. Together with two cover bounds and
the contact count, 340 kernel-checked cases prove the stated
coefficient. The remaining gap to one quarter is 0.055.
-/

namespace Erdos917
open SimpleGraph

universe u

theorem triangle_305 : CoupledTriangleCost.{u} 0.39 :=
  Accounts.contact_program_cost Slots.Certificate3900.result (by norm_num) (by norm_num) (by norm_num)

theorem Coupled.arcs_61 {V : Type*} [Fintype V] {G F : SimpleGraph V}
    (pair : Coupled G F) (crit : EdgeCritical G 5) (le : F ≤ G) :
    ((arcs F).card : ℝ) ≤ 0.61 * (Fintype.card V : ℝ)^2 + 4 * Fintype.card V := by
  have raw := triangle_305.arcs (by norm_num) pair crit le
  linarith only [raw]

/-- This version allows isolated vertices. -/
theorem density_305 {ε : ℝ} (he : 0 < ε) :
    ∃ N : ℕ, ∀ {V : Type*} [Fintype V], N ≤ Fintype.card V →
      ∀ {G : SimpleGraph V} [DecidableRel G.Adj], EdgeCritical G 5 →
        (G.edgeFinset.card : ℝ) < (0.305 + ε) * Fintype.card V ^ 2 :=
  triangle_305.density (by norm_num) (by norm_num) he

/-- The formulation with the vertex and edge conditions of problem 917. -/
theorem strict_density_305 {ε : ℝ} (he : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      StrictCritical G 6 → (G.edgeFinset.card : ℝ) < (0.305 + ε) * n ^ 2 :=
  triangle_305.strict (by norm_num) (by norm_num) he

end Erdos917
