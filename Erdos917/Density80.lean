import Erdos917.WeightedBudget
import Erdos917.Third

/-!
# A six-critical density bound of 80/243

This is an upper bound for part (ii) of problem 917. It holds also
with isolated vertices. The gap to one quarter is still positive.
-/

namespace Erdos917
open SimpleGraph

/-- Apply the bound on the retained graph. With one unit of error
for the discarded arcs and one for the finite corrections, the edge
bound has an arbitrarily small error. -/
theorem density_80_243 {ε : ℝ} (he : 0 < ε) :
    ∃ N : ℕ, ∀ {V : Type*} [Fintype V], N ≤ Fintype.card V →
      ∀ {G : SimpleGraph V} [DecidableRel G.Adj], EdgeCritical G 5 →
        (G.edgeFinset.card : ℝ) < (80/243 + ε) * Fintype.card V ^ 2 := by
  obtain ⟨N,cut⟩ := narrowApproximation he
  obtain ⟨M,hm⟩ := exists_nat_gt (5/ε)
  refine ⟨max N (max M 4),?_⟩
  intro V _ hn G _ crit
  obtain ⟨F,le,nar,count⟩ := cut (le_trans (le_max_left N _) hn) crit
  have lower := le_trans (le_max_right N (max M 4)) hn
  have big : 4 ≤ (Fintype.card V : ℝ) := by
    exact_mod_cast le_trans (le_max_right M 4) lower
  have enough : 5 ≤ ε * Fintype.card V := by
    rw [mul_comm,← div_le_iff₀ he]
    exact hm.le.trans (Nat.cast_le.mpr (le_trans (le_max_left M 4) lower))
  have upper := nar.arcs_160_243 crit le
  unfold scaleN at upper
  rw [arcs_edges G,Nat.cast_mul,Nat.cast_ofNat] at count
  linarith only [upper,count,big,
    mul_le_mul_of_nonneg_right enough (Nat.cast_nonneg (Fintype.card V))]

/-- The formulation with the vertex and edge conditions of problem 917. -/
theorem strict_density_80_243 {ε : ℝ} (he : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      StrictCritical G 6 → (G.edgeFinset.card : ℝ) < (80/243 + ε) * n ^ 2 := by
  obtain ⟨N,upper⟩ := density_80_243 he
  refine ⟨N,?_⟩
  intro n hn H _ crit
  have c : EdgeCritical H 5 := StrictCritical.edgeCritical (k := 5) crit
  simpa only [Fintype.card_fin] using upper (V := Fin n) (by simpa only [Fintype.card_fin]) c

end Erdos917
