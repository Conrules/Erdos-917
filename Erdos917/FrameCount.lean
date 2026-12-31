import Erdos917.FrameSources
import Erdos917.FrameAvoid

/-!
# Uncolored vertices and the excess in the four-anchor estimate
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {v : Fin 4 → V}
    {x y z p q : V} {i j k l : Fin 4} {f : V → Fin 5} {g : Fin 4 → Fin 5}

noncomputable def unframedPairs (G F : SimpleGraph V) (v : Fin 4 → V) :=
  univ.filter fun x => (labels F v x).card = 2 ∧ x ∉ framePart G F v

noncomputable def saturatedTriples (G F : SimpleGraph V) (v : Fin 4 → V) :=
  univ.filter fun x => (labels F v x).card = 3 ∧ 6 ≤ stopCount G F v x

theorem FourFrame.frame_point (r : FourFrame G F v) (crit : EdgeCritical G 5)
    (pair : Coupled G F) (le : F ≤ G) (all : ∀ k, Center F v k) (z : V) :
    7 + stopCount G F v z +
        (if (labels F v z).card = 2 ∧ z ∉ framePart G F v then 1 else 0) ≤
      4 * (labels F v z).card + (quickCenters G F v z).card +
      3 * (if z ∈ Set.range v then 1 else 0) +
      (if (labels F v z).card = 3 ∧ 6 ≤ stopCount G F v z then 1 else 0) +
      3 * (if 10 ≤ stopCount G F v z then 1 else 0) := by
  have h := r.terminal_point crit pair le all z
  have pos := card_pos.mpr (r.no_blank crit pair le all z)
  by_cases anchor : z ∈ Set.range v
  · rw [if_pos anchor]
    obtain ⟨i,rfl⟩ := anchor
    rw [r.no_anchor_stop crit pair le all i]
    split_ifs <;> omega
  rw [if_neg anchor] at h ⊢
  by_cases bad : (labels F v z).card = 2 ∧ z ∉ framePart G F v
  · by_cases paid : 0 < stopCount G F v z
    · obtain ⟨i,hi⟩ := r.frame_label_of_stop crit pair le all bad.1 paid
      exact (bad.2 (mem_filter.mpr ⟨mem_univ _,i,Or.inr hi⟩)).elim
    rw [if_pos bad]
    omega
  rw [if_neg bad]
  by_cases three : (labels F v z).card = 3
  · rw [if_pos three] at h
    by_cases six : 6 ≤ stopCount G F v z
    · rw [if_pos (And.intro three six)]
      omega
    omega
  rw [if_neg three] at h
  omega

theorem frame_excess (crit : EdgeCritical G 5) (pair : Coupled G F) (le : F ≤ G)
    (clique : ∀ a b, a ≠ b → F.Adj (v a) (v b)) :
    7 * Fintype.card V + (unframedPairs G F v).card ≤
      4 * (∑ i, lack F (v i)) + (saturatedTriples G F v).card +
        3 * (terminals G F v).card + 12 := by
  have all (k) : Center F v k := clique k
  have r := frame_of_two (fun a b h => le (clique a b h)) (all 0) (all 1) (by decide)
  have base := sum_le_sum (s := univ) fun z _ => r.frame_point crit pair le all z
  have anchors : (∑ z : V, if z ∈ Set.range v then 1 else 0 : ℕ) ≤ 4 := by
    rw [← card_filter]
    have sub : univ.filter (fun z => z ∈ Set.range v) ⊆ univ.image v := by
      intro z hz
      obtain ⟨j,eq⟩ := (mem_filter.mp hz).2
      exact mem_image.mpr ⟨j,mem_univ _,eq⟩
    exact ((card_le_card sub).trans card_image_le).trans (by simp)
  unfold unframedPairs saturatedTriples terminals
  simp only [sum_add_distrib,sum_const,smul_eq_mul,card_univ,← mul_sum,label_total,← card_filter] at base
  rw [← card_filter] at anchors
  have total := r.stop_total crit pair le all
  omega

end Erdos917