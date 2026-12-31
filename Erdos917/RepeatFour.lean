import Erdos917.RepeatFrame

/-!
# A four-anchor inequality including all repeated cell contacts
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {v : Fin 4 → V}
    {x y z p q : V} {i j k l : Fin 4} {f : V → Fin 5} {g : Fin 4 → Fin 5}

noncomputable def repeatWeight (G F : SimpleGraph V) (v : Fin 4 → V) (z : V) : ℕ :=
  if (labels F v z).card = 2 then (repeats G F v z).card else 3 * (repeats G F v z).card

theorem FourFrame.repeat_point (r : FourFrame G F v) (crit : EdgeCritical G 5)
    (pair : Coupled G F) (le : F ≤ G) (all : ∀ k, Center F v k) (z : V) :
    7 + stopCount G F v z + repeatWeight G F v z +
        (if z ∈ unframedPairs G F v then 1 else 0) ≤
      4 * (labels F v z).card + (quickCenters G F v z).card +
      3 * (if z ∈ Set.range v then 1 else 0) +
      (if (labels F v z).card = 3 then 1 else 0) +
      3 * (if labels F v z = univ then 1 else 0) := by
  unfold repeatWeight
  by_cases two : (labels F v z).card = 2
  · rw [if_pos two]
    have := r.binary_slack crit pair le all two
    omega
  have good : z ∉ unframedPairs G F v := fun h => two (mem_filter.mp h).2.1
  rw [if_neg two,if_neg good]
  have pos := card_pos.mpr (r.no_blank crit pair le all z)
  by_cases one : (labels F v z).card = 1
  · rw [r.one_repeat_zero crit pair le all one]
    have h := r.frame_point crit pair le all z
    have tiny : stopCount G F v z ≤ 3 :=
      le_trans (by have q := r.repeat_budget crit pair le all two; omega) (one_capacity G one)
    rw [if_neg (show ¬((labels F v z).card = 3 ∧ 6 ≤ stopCount G F v z) by omega),
      if_neg (show ¬10 ≤ stopCount G F v z by omega)] at h
    omega
  have h := r.repeat_budget crit pair le all two
  by_cases three : (labels F v z).card = 3
  · rw [if_pos three]
    have := r.triple_capacity crit pair le all three
    omega
  have bound := card_le_univ (labels F v z)
  rw [Fintype.card_fin] at bound
  have full : labels F v z = univ := eq_univ_of_card _ (by rw [Fintype.card_fin]; omega)
  rw [if_pos full]
  have := four_capacity G F v z
  omega

theorem repeat_four_cost (crit : EdgeCritical G 5) (pair : Coupled G F) (le : F ≤ G)
    (clique : ∀ a b, a ≠ b → F.Adj (v a) (v b)) :
    7 * Fintype.card V + (∑ z, repeatWeight G F v z) + (unframedPairs G F v).card ≤
      4 * (∑ i, lack F (v i)) + (missesThreeOfFour F v).card +
        3 * (missesFour F v).card + 12 := by
  have all (k) : Center F v k := clique k
  have r := frame_of_two (fun a b h => le (clique a b h)) (all 0) (all 1) (by decide)
  have base := sum_le_sum (s := univ) fun z _ => r.repeat_point crit pair le all z
  have anchors : (∑ z : V, if z ∈ Set.range v then 1 else 0 : ℕ) ≤ 4 := by
    rw [← card_filter]
    have sub : univ.filter (fun z => z ∈ Set.range v) ⊆ univ.image v := by
      intro z hz
      obtain ⟨j,eq⟩ := (mem_filter.mp hz).2
      exact mem_image.mpr ⟨j,mem_univ _,eq⟩
    exact ((card_le_card sub).trans card_image_le).trans (by simp)
  unfold missesThreeOfFour missesFour
  simp only [sum_add_distrib,sum_const,smul_eq_mul,card_univ,← mul_sum,label_total,← card_filter] at base
  rw [← card_filter] at anchors
  rw [filter_mem_eq_inter,univ_inter] at base
  have total := r.stop_total crit pair le all
  omega

end Erdos917