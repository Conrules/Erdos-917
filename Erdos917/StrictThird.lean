import Erdos917.Forbid
import Erdos917.Third

/-!
# A fixed gap below one third

The proof applies to edge-critical graphs, allowing isolated
vertices. It uses no assumption on the size of an induced matching
or the number of four-cliques.
-/

namespace Erdos917
open SimpleGraph

/-- The retained graph has fewer than 6659/10000 times the shifted
order squared in oriented edges. The linear correction and deletion
cost can be absorbed into an arbitrary positive error. -/
theorem density_33295 {ε : ℝ} (he : 0 < ε) :
    ∃ N : ℕ, ∀ {V : Type*} [Fintype V], N ≤ Fintype.card V →
      ∀ {G : SimpleGraph V} [DecidableRel G.Adj], EdgeCritical G 5 →
        (G.edgeFinset.card : ℝ) < (0.33295 + ε) * Fintype.card V ^ 2 := by
  obtain ⟨N,cut⟩ := narrowApproximation he
  obtain ⟨M,hm⟩ := exists_nat_gt (6/ε)
  refine ⟨max N (max M 10000),?_⟩
  intro V _ hn G _ crit
  obtain ⟨F,le,nar,count⟩ := cut (le_trans (le_max_left N _) hn) crit
  have lower := le_trans (le_max_right N (max M 10000)) hn
  have big : 10000 ≤ (Fintype.card V : ℝ) := by
    exact_mod_cast le_trans (le_max_right M 10000) lower
  have enough : 6 ≤ ε * Fintype.card V := by
    rw [mul_comm,← div_le_iff₀ he]
    exact hm.le.trans (Nat.cast_le.mpr (le_trans (le_max_left M 10000) lower))
  have upper := nar.strict_arcs crit le (by unfold scaleN; linarith)
  unfold scaleN at upper
  rw [arcs_edges G,Nat.cast_mul,Nat.cast_ofNat] at count
  linarith only [upper,count,big,
    mul_le_mul_of_nonneg_right enough (Nat.cast_nonneg (Fintype.card V))]

/-- In particular, a concrete constant strictly below one third. -/
theorem below_one_third :
    ∃ N : ℕ, ∀ {V : Type*} [Fintype V], N ≤ Fintype.card V →
      ∀ {G : SimpleGraph V} [DecidableRel G.Adj], EdgeCritical G 5 →
        (G.edgeFinset.card : ℝ) < 333/1000 * Fintype.card V ^ 2 := by
  have eq : (333/1000 : ℝ) = 0.33295 + 0.00005 := by norm_num
  rw [eq]
  exact density_33295 (by norm_num)

/-- The formulation with the vertex and edge conditions of problem 917. -/
theorem strict_density_33295 {ε : ℝ} (he : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      StrictCritical G 6 → (G.edgeFinset.card : ℝ) < (0.33295 + ε) * n ^ 2 := by
  obtain ⟨N,upper⟩ := density_33295 he
  refine ⟨N,?_⟩
  intro n hn H _ crit
  have c : EdgeCritical H 5 := StrictCritical.edgeCritical (k := 5) crit
  simpa only [Fintype.card_fin] using upper (V := Fin n) (by simpa only [Fintype.card_fin]) c

end Erdos917
