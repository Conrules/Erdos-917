import Erdos917.ChainBinary
import Erdos917.ChainSmall

/-!
# A stronger missing-degree bound on retained four-cliques

Including the triple targets and charging exterior sources gives

  12 n ≤ 7 ∑ lack + 4 (number of vertices missing all four anchors) + 48.

The correction for vertices missing the whole clique matters. The
improvement over the earlier inequality is strongest when there are few.
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {v : Fin 4 → V}

theorem FourFrame.chain_point (r : FourFrame G F v) (crit : EdgeCritical G 5)
    (pair : Coupled G F) (le : F ≤ G) (all : ∀ k, Center F v k) (z : V) :
    12 + sourceCount G F v z + 2 * (serves G F v z).card + (usedSpare G F v z).card ≤
      7 * (labels F v z).card + (lockLabels G F v z).card + (targetCenters G F v z).card +
      2 * (cellLabels F v z).card + 8 * (if z ∈ Set.range v then 1 else 0) +
      4 * (if labels F v z = univ then 1 else 0) := by
  have pos := card_pos.mpr (r.no_blank crit pair le all z)
  have size := usedSpare_size G F v z
  by_cases one : (labels F v z).card = 1
  · obtain ⟨zero,unit⟩ := r.single_label crit pair.narrow le one
    have empty : usedSpare G F v z = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro j hj
      have := (mem_filter.mp (mem_filter.mp hj).1).2.1
      omega
    rw [empty,card_empty]
    by_cases out : z ∈ Set.range v
    · rw [if_pos out]
      have := one_capacity G one
      omega
    rw [if_neg out] at unit
    have no := r.single_capacity crit pair le all one out
    have roots := target_full out (Or.inl one) (show (serves G F v z).card + 1 = (labels F v z).card by omega)
    omega
  by_cases two : (labels F v z).card = 2
  · have count := r.binary_capacity crit pair le all two
    have sum := r.spare_two crit pair le all two
    by_cases once : (serves G F v z).card = 1
    · have locked := (lock_exists two once).1
      omega
    omega
  by_cases three : (labels F v z).card = 3
  · have count := r.triple_capacity crit pair le all three
    have sum := r.spare_three crit pair le all three
    by_cases twice : (serves G F v z).card = 2
    · have out := nonanchor_of_two all (show 2 ≤ (labels F v z).card by omega)
      have roots := target_full out (Or.inr three) (show (serves G F v z).card + 1 = (labels F v z).card by omega)
      omega
    by_cases zero : (serves G F v z).card = 0
    · omega
    obtain ⟨l,hl⟩ := card_pos.mp (show 0 < (serves G F v z).card by omega)
    have vc := visible_sum F v z
    obtain ⟨k,hk⟩ := card_pos.mp (show 0 < (visible F v z).card by omega)
    have edge := mem_visible.mp hk
    have ne : k ≠ l := fun e => mem_labels.mp (serves_subset G F v z hl) (e ▸ edge)
    have gap := r.spare_gap crit pair le all (by omega : 2 ≤ (labels F v z).card)
      edge ne (Or.inr hl)
    omega
  have max := card_le_univ (labels F v z)
  rw [Fintype.card_fin] at max
  have full : labels F v z = univ := eq_univ_of_card _ (by rw [Fintype.card_fin]; omega)
  rw [if_pos full]
  have count := four_capacity G F v z
  omega

theorem chain_four_cost (crit : EdgeCritical G 5) (pair : Coupled G F) (le : F ≤ G)
    (clique : ∀ a b, a ≠ b → F.Adj (v a) (v b)) :
    12 * Fintype.card V ≤ 7 * (∑ i, lack F (v i)) + 4 * (missesFour F v).card + 48 := by
  have all (k) : Center F v k := clique k
  have r := frame_of_two (fun a b h => le (clique a b h)) (all 0) (all 1) (by decide)
  have base := sum_le_sum (s := univ) fun z _ => r.chain_point crit pair le all z
  have anchors : (∑ z : V, if z ∈ Set.range v then 1 else 0 : ℕ) ≤ 4 := by
    rw [← card_filter]
    have sub : univ.filter (fun z => z ∈ Set.range v) ⊆ univ.image v := by
      intro z hz
      obtain ⟨j,eq⟩ := (mem_filter.mp hz).2
      exact mem_image.mpr ⟨j,mem_univ _,eq⟩
    exact ((card_le_card sub).trans card_image_le).trans (by simp)
  have hidden : (∑ z, if labels F v z = univ then 1 else 0 : ℕ) =
      (missesFour F v).card := (card_filter _ _).symm
  simp only [sum_add_distrib,sum_const,smul_eq_mul,card_univ,← mul_sum,label_total,hidden] at base
  have first := r.serves_total crit pair.narrow le
  have second := r.used_total crit pair.narrow le all
  have third := r.source_total crit pair le all
  omega

end Erdos917