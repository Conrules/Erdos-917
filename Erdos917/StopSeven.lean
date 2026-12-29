import Erdos917.StopExact

/-!
# A 7/4 bound with explicit corrections for vertices missing three or four anchors

Only the singleton targets and the actual boundary hits are counted.
Each binary vertex pays at most once, even across distinct centers.
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {v : Fin 4 → V}



theorem FourFrame.seven_point (r : FourFrame G F v) (crit : EdgeCritical G 5)
    (pair : Coupled G F) (le : F ≤ G) (all : ∀ k, Center F v k) (z : V) :
    7 + stopCount G F v z ≤
      4 * (labels F v z).card + (quickCenters G F v z).card +
      6 * (if z ∈ Set.range v then 1 else 0) +
      (if (labels F v z).card = 3 then 1 else 0) +
      3 * (if labels F v z = univ then 1 else 0) := by
  have pos := card_pos.mpr (r.no_blank crit pair le all z)
  by_cases two : (labels F v z).card = 2
  · have cap := r.binary_stop_one crit pair le all two
    omega
  have old : stopCount G F v z ≤ sourceCount G F v z :=
    (r.stop_le_quick crit pair le all z).trans (quick_le_old fun h => (two h).elim)
  by_cases one : (labels F v z).card = 1
  · by_cases out : z ∈ Set.range v
    · rw [if_pos out]
      have := one_capacity G one
      omega
    have zero := (r.single_label crit pair.narrow le one).1
    have no := r.single_capacity crit pair le all one out
    have roots := target_full out (Or.inl one) (show (serves G F v z).card + 1 = (labels F v z).card by omega)
    rw [quickCenters_of_one G one]
    omega
  by_cases three : (labels F v z).card = 3
  · rw [if_pos three]
    have := r.triple_capacity crit pair le all three
    omega
  have max := card_le_univ (labels F v z)
  rw [Fintype.card_fin] at max
  have full : labels F v z = univ := eq_univ_of_card _ (by rw [Fintype.card_fin]; omega)
  rw [if_pos full]
  have count := four_capacity G F v z
  omega

theorem seven_four_cost (crit : EdgeCritical G 5) (pair : Coupled G F) (le : F ≤ G)
    (clique : ∀ a b, a ≠ b → F.Adj (v a) (v b)) :
    7 * Fintype.card V ≤ 4 * (∑ i, lack F (v i)) + (missesThreeOfFour F v).card +
      3 * (missesFour F v).card + 24 := by
  have all (k) : Center F v k := clique k
  have r := frame_of_two (fun a b h => le (clique a b h)) (all 0) (all 1) (by decide)
  have base := sum_le_sum (s := univ) fun z _ => r.seven_point crit pair le all z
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
  have total := r.stop_total crit pair le all
  omega

end Erdos917