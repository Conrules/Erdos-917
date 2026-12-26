import Erdos917.Threshold

/-!
# How much of the graph lies on the three shores?

Count the missing incidences at each vertex. A vertex seeing all
three anchors is counted twice and one seeing exactly two is counted
once. Any other vertex has at least two missing incidences.
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] (F : SimpleGraph V) (a b c : V)

noncomputable def withAnchor := univ.filter fun x => ¬F.Adj a x ∧ F.Adj b x ∧ F.Adj c x

theorem withAnchor_le : (withAnchor F a b c).card ≤ (shore F a b c).card + 1 := by
  refine (card_le_card (t := insert a (shore F a b c)) ?_).trans (card_insert_le _ _)
  intro x hx
  by_cases xa : x = a
  · exact mem_insert.mpr (Or.inl xa)
  exact mem_insert.mpr (Or.inr ((mem_shore F).mpr ⟨xa,(mem_filter.mp hx).2⟩))

theorem three_incidences :
    2 * Fintype.card V ≤ lack F a + lack F b + lack F c +
      (withAnchor F a b c).card + (withAnchor F b a c).card + (withAnchor F c a b).card +
      2 * (common3 F a b c).card := by
  have units : 2 * Fintype.card V = ∑ _ : V, (2 : ℕ) := by
    rw [sum_const,card_univ,smul_eq_mul,mul_comm]
  rw [units]
  simp only [lack,withAnchor,common3,card_filter,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro x _
  by_cases ha : F.Adj a x <;> by_cases hb : F.Adj b x <;> by_cases hc : F.Adj c x <;>
    simp [ha,hb,hc]

theorem three_shores :
    2 * Fintype.card V ≤ cost F 4 a + cost F 4 b + cost F 4 c +
      (shore F a b c).card + (shore F b a c).card + (shore F c a b).card +
      2 * ((common3 F a b c).card : ℝ) := by
  have h := three_incidences F a b c
  have p := withAnchor_le F a b c
  have q := withAnchor_le F b a c
  have r := withAnchor_le F c a b
  unfold cost
  norm_cast
  omega

theorem thresholds_nonneg : 0 ≤ thresholds F a b c :=
  add_nonneg (add_nonneg (threshold_nonneg F _ _ _) (threshold_nonneg F _ _ _))
    (threshold_nonneg F _ _ _)

theorem thresholds_lower :
    4 * Fintype.card V - 3 * (cost F 4 a + cost F 4 b + cost F 4 c) -
      4 * ((common3 F a b c).card : ℝ) ≤ thresholds F a b c := by
  have low (u v w : V) :
      2 * ((shore F u v w).card : ℝ) - cost F 4 u ≤ threshold F u v w := le_max_right _ _
  unfold thresholds
  linarith only [three_shores F a b c,low a b c,low b a c,low c a b]

end Erdos917
