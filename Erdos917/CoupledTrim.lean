import Erdos917.CoupledBuild

/-!
# A uniform approximation with different omitted colors

No restriction on induced matchings is imposed on the original
graph. Every coloring after any retained edge deletion satisfies
the conclusion simultaneously at the two non-bipartite ends.
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

theorem coupledApproximation {ε : ℝ} (he : 0 < ε) :
    ∃ N : ℕ, ∀ {V : Type*} [Fintype V], N ≤ Fintype.card V →
      ∀ {G : SimpleGraph V}, EdgeCritical G 5 →
        ∃ F : SimpleGraph V, F ≤ G ∧ Coupled G F ∧
          ((arcs G).card : ℝ) ≤ (arcs F).card + ε * Fintype.card V ^ 2 := by
  let δ := ε / 30
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨N,budget⟩ := trimPrivate (by positivity : 0 < min δ (min (δ^2) (δ^4)))
  obtain ⟨L,large⟩ := exists_nat_gt (max (1/δ) (2/δ^7))
  refine ⟨max N L,?_⟩
  intro V _ hn G crit
  let n : ℝ := Fintype.card V
  have pos : 0 ≤ n := Nat.cast_nonneg _
  have size : max (1/δ) (2/δ^7) < n :=
    large.trans_le (Nat.cast_le.mpr (le_trans (le_max_right N L) hn))
  have big : 1 < δ*n := by
    rw [mul_comm,← div_lt_iff₀ hd]
    exact lt_of_le_of_lt (le_max_left _ _) size
  have bigger : 2 ≤ δ^7*n := by
    rw [mul_comm,← div_le_iff₀ (by positivity : 0 < δ^7)]
    exact (le_max_right _ _).trans size.le
  let k := ⌈δ*n⌉₊
  have low : δ*n ≤ k := Nat.le_ceil _
  have high : (k : ℝ) < δ*n+1 := Nat.ceil_lt_add_one (by positivity)
  obtain ⟨B,hb,priv⟩ := budget (le_trans (le_max_left N L) hn) G.Adj
  let D (x y : V) := G.Adj x y ∧ (x,y) ∉ B
  have small : (B.card : ℝ) ≤ δ*n^2 :=
    hb.le.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _))
  have cap : (B.card : ℝ) ≤ δ^4*n^2 :=
    hb.le.trans (mul_le_mul_of_nonneg_right
      ((min_le_right _ _).trans (min_le_right _ _)) (sq_nonneg _))
  have rows : (B.card : ℝ) ≤ δ^2*n^2 :=
    hb.le.trans (mul_le_mul_of_nonneg_right
      ((min_le_right _ _).trans (min_le_left _ _)) (sq_nonneg _))
  have exc := fewExceptions crit (show PrivateBudget G D B.card from priv) hd low cap
  have wide := few_wide B hd low rows
  have col := few_collisions crit hd low bigger
  obtain ⟨F,le,ok,count⟩ := coupled_from_budget crit B k
  refine ⟨F,le,ok,?_⟩
  have count' : ((arcs G).card : ℝ) ≤ (arcs F).card + 2 *
      ((B.card : ℝ) + (exceptions G D k).card + n * (5 * (k : ℝ) + 1) +
        (overmarked B k ×ˢ (univ : Finset V)).card + (collisions G k).card) := by
    unfold n D
    exact_mod_cast count
  have cuts : n * (5 * (k : ℝ) + 1) ≤ 11 * δ * n ^ 2 := by
    have rel : 5 * (k : ℝ) + 1 ≤ 11 * δ * n := by linarith only [high,big]
    exact (mul_le_mul_of_nonneg_left rel pos).trans_eq (by ring)
  unfold n at small count' cuts
  unfold δ at small exc cuts wide col
  linarith only [count',small,exc,cuts,wide,col]

end Erdos917
