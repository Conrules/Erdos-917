import Erdos917.SampleRows

/-!
# Weighted seven-vertex inequalities from repeated cell contacts
-/

namespace Erdos917.Sample
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {v : Fin 4 → V}
    {x y z p q u t : V} {i j k : Fin 4} {H : ℕ} {w : V → V → ℕ}

noncomputable def total (w : V → V → ℕ) : ℕ := ∑ t, ∑ u, w t u

noncomputable def sampleSum (F : SimpleGraph V) (v : Fin 4 → V) (w : V → V → ℕ) : ℕ :=
  ∑ t, ∑ u, w t u * (∑ z, observedCost F v z t u)

theorem sample_sum_bound (le : F ≤ G) (v : Fin 4 → V)
    (row : ∀ t, (∑ u, w t u) ≤ H) (col : ∀ u, (∑ t, w t u) ≤ H) :
    sampleSum F v w ≤ total w * (∑ z, repeatWeight G F v z) + 24 * Fintype.card V * H := by
  have h := sum_le_sum (s := univ) (fun z _ => observed_weight le v z row col)
  have eq : sampleSum F v w = ∑ z, ∑ t, ∑ u, w t u * observedCost F v z t u := by
    unfold sampleSum
    simp only [Finset.mul_sum]
    conv_rhs => rw [sum_comm]
    apply sum_congr rfl
    intro t _
    rw [sum_comm]
  rw [eq]
  refine h.trans_eq ?_
  rw [sum_add_distrib,← Finset.mul_sum,sum_const,card_univ,smul_eq_mul]
  unfold total
  ring

/-- The two extra samples may be weighted jointly. The row and column
bounds allow weights depending on all their edges to the four roots
and on their mutual edge. -/
theorem repeat_test (crit : EdgeCritical G 5) (pair : Coupled G F) (le : F ≤ G)
    (clique : ∀ i j, i ≠ j → F.Adj (v i) (v j))
    (row : ∀ t, (∑ u, w t u) ≤ H) (col : ∀ u, (∑ t, w t u) ≤ H) :
    total w * (7 * Fintype.card V) + sampleSum F v w +
        total w * (unframedPairs G F v).card ≤
      total w * (4 * (∑ i, lack F (v i)) + (missesThreeOfFour F v).card +
        3 * (missesFour F v).card + 12) + 24 * Fintype.card V * H := by
  have a := sample_sum_bound le v row col
  have b := Nat.mul_le_mul_left (total w) (repeat_four_cost crit pair le clique)
  simp only [mul_add] at b ⊢
  omega

theorem total_le (cap : ∀ t u, w t u ≤ H) :
    total w ≤ Fintype.card V * (Fintype.card V * H) := by
  have b := sum_le_sum (s := univ) (fun t _ =>
    sum_le_sum (s := univ) (fun u _ => cap t u))
  simpa only [total,sum_const,card_univ,smul_eq_mul] using b

/-- An explicit quadratic error for every bounded integer multiplier.
All terms in the main inequality are functions of the retained edges. -/
theorem seven_test (crit : EdgeCritical G 5) (pair : Coupled G F) (le : F ≤ G)
    (clique : ∀ i j, i ≠ j → F.Adj (v i) (v j))
    (cap : ∀ t u, w t u ≤ H) :
    total w * (7 * Fintype.card V) + sampleSum F v w ≤
      total w * (4 * (∑ i, lack F (v i)) + (missesThreeOfFour F v).card +
        3 * (missesFour F v).card) + 36 * (Fintype.card V)^2 * H := by
  have row (t : V) : (∑ u, w t u) ≤ Fintype.card V * H := by
    simpa using sum_le_sum (s := univ) (fun u _ => cap t u)
  have col (u : V) : (∑ t, w t u) ≤ Fintype.card V * H := by
    simpa using sum_le_sum (s := univ) (fun t _ => cap t u)
  have h := repeat_test crit pair le clique row col
  have k := total_le cap
  linarith only [h,k,Nat.zero_le (total w * (unframedPairs G F v).card)]

end Erdos917.Sample
