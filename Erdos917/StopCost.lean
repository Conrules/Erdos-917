import Erdos917.StopBinary

/-!
# A second bound on the total missing degree of a retained four-clique

If C and D count the lists of sizes three and four, respectively,
the joint charging gives 19 n ≤ 11 ∑ lack + C + 7 D + 72.
It improves the ordinary chain bound when 7 C + 5 D < n + 24.
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {v : Fin 4 → V}


noncomputable def missesThreeOfFour (F : SimpleGraph V) (v : Fin 4 → V) :=
  univ.filter fun z => (labels F v z).card = 3

set_option maxHeartbeats 600000 in
theorem FourFrame.stop_point (r : FourFrame G F v) (crit : EdgeCritical G 5)
    (pair : Coupled G F) (le : F ≤ G) (all : ∀ k, Center F v k) (z : V) :
    38 + 3 * sourceCount G F v z + quickCount G F v z +
      4 * (serves G F v z).card + 2 * (usedSpare G F v z).card ≤
      22 * (labels F v z).card + 2 * (lockLabels G F v z).card + 3 * (targetCenters G F v z).card +
      4 * (cellLabels F v z).card + (quickCenters G F v z).card +
      28 * (if z ∈ Set.range v then 1 else 0) +
      2 * (if (labels F v z).card = 3 then 1 else 0) +
      14 * (if labels F v z = univ then 1 else 0) := by
  have pos := card_pos.mpr (r.no_blank crit pair le all z)
  have size := usedSpare_size G F v z
  have short (ne : (labels F v z).card ≠ 2) : quickCount G F v z ≤ sourceCount G F v z :=
    quick_le_old (fun e => (ne e).elim)
  by_cases one : (labels F v z).card = 1
  · have q := short (by omega)
    obtain ⟨zero,unit⟩ := r.single_label crit pair.narrow le one
    have empty : usedSpare G F v z = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro j hj
      have := (mem_filter.mp (mem_filter.mp hj).1).2.1
      omega
    rw [empty,card_empty,quickCenters_of_one G one]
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
    by_cases active : 0 < (serves G F v z).card + (usedSpare G F v z).card
    · have q := quick_le_old (fun _ => active)
      by_cases once : (serves G F v z).card = 1
      · have locked := (lock_exists two once).1
        omega
      omega
    by_cases nonzero : 0 < quickCount G F v z
    · obtain ⟨oneOld,threeNew⟩ := r.stop_binary crit pair le all two nonzero
      omega
    omega
  have q := short two
  by_cases three : (labels F v z).card = 3
  · rw [if_pos three]
    have count := r.triple_capacity crit pair le all three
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

theorem stop_four_cost (crit : EdgeCritical G 5) (pair : Coupled G F) (le : F ≤ G)
    (clique : ∀ a b, a ≠ b → F.Adj (v a) (v b)) :
    19 * Fintype.card V ≤ 11 * (∑ i, lack F (v i)) + (missesThreeOfFour F v).card +
      7 * (missesFour F v).card + 72 := by
  have all (k) : Center F v k := clique k
  have r := frame_of_two (fun a b h => le (clique a b h)) (all 0) (all 1) (by decide)
  have base := sum_le_sum (s := univ) fun z _ => r.stop_point crit pair le all z
  have anchors : (∑ z : V, if z ∈ Set.range v then 1 else 0 : ℕ) ≤ 4 := by
    rw [← card_filter]
    have sub : univ.filter (fun z => z ∈ Set.range v) ⊆ univ.image v := by
      intro z hz
      obtain ⟨j,eq⟩ := (mem_filter.mp hz).2
      exact mem_image.mpr ⟨j,mem_univ _,eq⟩
    exact ((card_le_card sub).trans card_image_le).trans (by simp)
  have hidden : (∑ z, if labels F v z = univ then 1 else 0 : ℕ) =
      (missesFour F v).card := (card_filter _ _).symm
  have triple : (∑ z, if (labels F v z).card = 3 then 1 else 0 : ℕ) =
      (missesThreeOfFour F v).card := (card_filter _ _).symm
  simp only [sum_add_distrib,sum_const,smul_eq_mul,card_univ,← mul_sum,label_total,hidden,triple] at base
  have first := r.serves_total crit pair.narrow le
  have second := r.used_total crit pair.narrow le all
  have third := r.source_total crit pair le all
  have fourth := r.quick_total crit pair le all
  omega

end Erdos917