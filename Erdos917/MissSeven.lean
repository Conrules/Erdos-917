import Erdos917.MissSingle

/-!
# Only the vertices with ten or more hits need the last correction in the four-anchor bound
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {v : Fin 4 → V}
    {x y z p q : V} {i j k l : Fin 4} {f : V → Fin 5} {g : Fin 4 → Fin 5}

theorem FourFrame.terminal_point (r : FourFrame G F v) (crit : EdgeCritical G 5)
    (pair : Coupled G F) (le : F ≤ G) (all : ∀ k, Center F v k) (z : V) :
    7 + stopCount G F v z ≤
      4 * (labels F v z).card + (quickCenters G F v z).card +
      6 * (if z ∈ Set.range v then 1 else 0) +
      (if (labels F v z).card = 3 then 1 else 0) +
      3 * (if 10 ≤ stopCount G F v z then 1 else 0) := by
  have h := r.seven_point crit pair le all z
  by_cases u : labels F v z = univ
  · rw [if_pos u] at h
    by_cases high : 10 ≤ stopCount G F v z
    · rw [if_pos high]
      exact h
    rw [u,card_univ,Fintype.card_fin]
    omega
  rw [if_neg u] at h
  omega

theorem terminal_seven_cost (crit : EdgeCritical G 5) (pair : Coupled G F) (le : F ≤ G)
    (clique : ∀ a b, a ≠ b → F.Adj (v a) (v b)) :
    7 * Fintype.card V ≤ 4 * (∑ i, lack F (v i)) + (missesThreeOfFour F v).card +
      3 * (terminals G F v).card + 24 := by
  have all (k) : Center F v k := clique k
  have r := frame_of_two (fun a b h => le (clique a b h)) (all 0) (all 1) (by decide)
  have base := sum_le_sum (s := univ) fun z _ => r.terminal_point crit pair le all z
  have anchors : (∑ z : V, if z ∈ Set.range v then 1 else 0 : ℕ) ≤ 4 := by
    rw [← card_filter]
    have sub : univ.filter (fun z => z ∈ Set.range v) ⊆ univ.image v := by
      intro z hz
      obtain ⟨j,eq⟩ := (mem_filter.mp hz).2
      exact mem_image.mpr ⟨j,mem_univ _,eq⟩
    exact ((card_le_card sub).trans card_image_le).trans (by simp)
  have hidden : (∑ z, if 10 ≤ stopCount G F v z then 1 else 0 : ℕ) =
      (terminals G F v).card := (card_filter _ _).symm
  have triple : (∑ z, if (labels F v z).card = 3 then 1 else 0 : ℕ) =
      (missesThreeOfFour F v).card := (card_filter _ _).symm
  simp only [sum_add_distrib,sum_const,smul_eq_mul,card_univ,← mul_sum,label_total,hidden,triple] at base
  have total := r.stop_total crit pair le all
  omega

end Erdos917