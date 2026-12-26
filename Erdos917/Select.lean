import Erdos917.Score

/-!
# Averaging at successive anchors

The second vertex pays for its overlap with the first. The third
pays for its two overlaps, but only needs a discounted score. These
estimates work at any prescribed thresholds.
-/

namespace Erdos917
open Finset SimpleGraph
open scoped Classical

variable {V : Type*}

theorem choose_below {S : Finset V} {f : V → ℝ} {t : ℝ}
    (non : 0 < (S.card : ℝ)) (bound : ∑ x ∈ S, f x ≤ S.card * t) :
    ∃ x ∈ S, f x ≤ t := by
  have n : S.Nonempty := card_pos.mp (by exact_mod_cast non)
  exact exists_le_of_sum_le (g := fun _ => t) n (by rw [sum_const,nsmul_eq_mul]; exact bound)

variable [Fintype V] (F : SimpleGraph V)

theorem score_on (S : Finset V) :
    ∑ x ∈ S, anchorScore F x ≤ ∑ x, anchorScore F x :=
  sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ => score_nonneg F x

theorem overlap_on (a : V) {S : Finset V} (sub : S ⊆ outNbr F a) :
    ∑ x ∈ S, (overlap F a x : ℝ) ≤ rowLoss F a := by
  unfold rowLoss
  rw [Nat.cast_sum]
  exact sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => Nat.cast_nonneg _

theorem common_count (a b : V) :
    scaleN V - cost F 2 a - cost F 2 b ≤ ((outNbr F a ∩ outNbr F b).card : ℝ) := by
  have bound : (outNbr F a).card + (outNbr F b).card ≤
      Fintype.card V + (outNbr F a ∩ outNbr F b).card := by
    rw [← card_union_add_card_inter]
    exact Nat.add_le_add_right (card_le_univ _) _
  have cast : ((outNbr F a).card : ℝ) + (outNbr F b).card ≤
      Fintype.card V + ((outNbr F a ∩ outNbr F b).card : ℝ) := by exact_mod_cast bound
  have n : (Fintype.card V : ℝ) ≤ scaleN V := by unfold scaleN; linarith
  linarith only [nbr_cost F a,nbr_cost F b,cast,n]

theorem pick_neighbor (a : V) {u t : ℝ} (non : cost F 2 a < scaleN V)
    (bound : (∑ x, anchorScore F x) + u * rowLoss F a ≤
      (scaleN V - cost F 2 a) * t) :
    ∃ b, F.Adj a b ∧ anchorScore F b + u * overlap F a b ≤ t := by
  have deg : ((outNbr F a).card : ℝ) = scaleN V - cost F 2 a := by linarith [nbr_cost F a]
  have pos : 0 < ((outNbr F a).card : ℝ) := by rw [deg]; exact sub_pos.mpr non
  have total : (∑ b ∈ outNbr F a, (anchorScore F b + u * overlap F a b)) ≤
      (outNbr F a).card * t := by
    rw [sum_add_distrib,← mul_sum,← Nat.cast_sum,deg]
    exact (add_le_add_left (score_on F _) _).trans bound
  obtain ⟨b,hb,ok⟩ := choose_below pos total
  exact ⟨b,(mem_outNbr F).mp hb,ok⟩

theorem pick_common (a b : V) {s u t : ℝ} (hs : 0 ≤ s) (hu : 0 ≤ u) (ht : 0 ≤ t)
    (non : 0 < scaleN V - cost F 2 a - cost F 2 b)
    (bound : s * ((rowLoss F a : ℝ) + rowLoss F b) + u * (∑ x, anchorScore F x) ≤
      (scaleN V - cost F 2 a - cost F 2 b) * t) :
    ∃ z, F.Adj a z ∧ F.Adj b z ∧
      s * ((overlap F a z : ℝ) + overlap F b z) + u * anchorScore F z ≤ t := by
  let S := outNbr F a ∩ outNbr F b
  have count : scaleN V - cost F 2 a - cost F 2 b ≤ (S.card : ℝ) := common_count F a b
  have total : (∑ z ∈ S, (s * ((overlap F a z : ℝ) + overlap F b z) + u * anchorScore F z)) ≤
      S.card * t := by
    rw [sum_add_distrib,← mul_sum,← mul_sum,sum_add_distrib]
    have p := overlap_on F a (S := S) inter_subset_left
    have q := overlap_on F b (S := S) inter_subset_right
    exact (add_le_add (mul_le_mul_of_nonneg_left (add_le_add p q) hs)
      (mul_le_mul_of_nonneg_left (score_on F S) hu)).trans
      (bound.trans (mul_le_mul_of_nonneg_right count ht))
  obtain ⟨z,hz,ok⟩ := choose_below (non.trans_le count) total
  exact ⟨z,(mem_outNbr F).mp (mem_inter.mp hz).1,(mem_outNbr F).mp (mem_inter.mp hz).2,ok⟩

end Erdos917
