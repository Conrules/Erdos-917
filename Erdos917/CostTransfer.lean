import Erdos917.ExteriorAlgebra
import Erdos917.ExteriorTotal
import Erdos917.Third

/-!
# From greedy triangles to critical graphs

Package the transfer from the shifted cost on one greedy triangle
to a uniform asymptotic bound on the number of edges. This also
provides the bound in the stricter vertex-and-edge convention.
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

universe u

def CostOnTriangles (D : ℝ) : Prop :=
  ∀ {V : Type u} [Fintype V] {G F : SimpleGraph V} {a b c : V}, GreedyTriangle F a b c →
    EdgeCritical G 5 → Narrow G F → F ≤ G → 0 < (Fintype.card V : ℝ) →
      D * (Fintype.card V : ℝ)^2 ≤ totalCost F 4

theorem CostOnTriangles.arcs {D : ℝ} (hcost : CostOnTriangles.{u} D) (half : D ≤ 0.5)
    {V : Type u} [Fintype V] {G F : SimpleGraph V} (nar : Narrow G F)
    (crit : EdgeCritical G 5) (le : F ≤ G) :
    ((Erdos917.arcs F).card : ℝ) ≤ (1-D) * (Fintype.card V : ℝ)^2 + 4 * Fintype.card V := by
  have non := totalCost_nonneg F (k := 4) (by norm_num)
  have main : D * (Fintype.card V : ℝ)^2 ≤ totalCost F 4 := by
    rcases (Nat.cast_nonneg (α := ℝ) (Fintype.card V)).eq_or_lt with zero | pos
    · rw [← zero]
      simpa using non
    rcases lt_or_ge (totalCost F 4) (0.5 * (Fintype.card V : ℝ)^2) with low | enough
    · obtain ⟨a,b,c,h⟩ := greedy_triangle F pos low
      exact hcost h crit nar le pos
    exact (mul_le_mul_of_nonneg_right half (sq_nonneg _)).trans enough
  rw [totalCost_eq] at main
  linarith only [main]

theorem CostOnTriangles.density {D c ε : ℝ} (hcost : CostOnTriangles.{u} D)
    (half : D ≤ 0.5) (coef : 1-D ≤ 2*c) (he : 0 < ε) :
    ∃ N : ℕ, ∀ {V : Type u} [Fintype V], N ≤ Fintype.card V →
      ∀ {G : SimpleGraph V} [DecidableRel G.Adj], EdgeCritical G 5 →
        (G.edgeFinset.card : ℝ) < (c + ε) * Fintype.card V ^ 2 := by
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
  have upper := hcost.arcs half nar crit le
  rw [arcs_edges G,Nat.cast_mul,Nat.cast_ofNat] at count
  linarith only [upper,count,big,mul_le_mul_of_nonneg_right coef (sq_nonneg (Fintype.card V : ℝ)),
    mul_le_mul_of_nonneg_right enough (Nat.cast_nonneg (Fintype.card V))]

theorem CostOnTriangles.strict {D c ε : ℝ} (hcost : CostOnTriangles.{0} D)
    (half : D ≤ 0.5) (coef : 1-D ≤ 2*c) (he : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      StrictCritical G 6 → (G.edgeFinset.card : ℝ) < (c + ε) * n ^ 2 := by
  obtain ⟨N,upper⟩ := hcost.density half coef he
  refine ⟨N,?_⟩
  intro n hn H _ crit
  have p : EdgeCritical H 5 := StrictCritical.edgeCritical (k := 5) crit
  simpa only [Fintype.card_fin] using upper (V := Fin n) (by simpa only [Fintype.card_fin]) p

end Erdos917
