import Erdos917.FrameCount
import Erdos917.MissCommon

/-!
# How many vertices are outside the common four-coloring?
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {v : Fin 4 → V}
    {x y z p q : V} {i j k l : Fin 4} {f : V → Fin 5} {g : Fin 4 → Fin 5}

theorem FourFrame.frame_cover (r : FourFrame G F v) (crit : EdgeCritical G 5)
    (pair : Coupled G F) (le : F ≤ G) (all : ∀ k, Center F v k) :
    Fintype.card V ≤ (framePart G F v).card + (unframedPairs G F v).card +
      (missesThreeOfFour F v).card + (missesFour F v).card := by
  have unit (z : V) :
      1 ≤ (if z ∈ framePart G F v then 1 else 0 : ℕ) +
        (if (labels F v z).card = 2 ∧ z ∉ framePart G F v then 1 else 0) +
        (if (labels F v z).card = 3 then 1 else 0) +
        (if labels F v z = univ then 1 else 0) := by
    by_cases mem : z ∈ framePart G F v
    · rw [if_pos mem]; omega
    have out : z ∉ Set.range v := by
      rintro ⟨i,hi⟩
      exact mem (mem_filter.mpr ⟨mem_univ _,i,Or.inl hi.symm⟩)
    have pos := card_pos.mpr (r.no_blank crit pair le all z)
    by_cases one : (labels F v z).card = 1
    · obtain ⟨i,lab⟩ := card_eq_one.mp one
      exact (mem (mem_filter.mpr ⟨mem_univ _,i,Or.inr
        (frame_label_cell (mem_cell.mpr ⟨out,lab⟩))⟩)).elim
    by_cases full : labels F v z = univ
    · rw [if_pos full]; omega
    have bound := card_le_univ (labels F v z)
    rw [Fintype.card_fin] at bound
    have lt : (labels F v z).card < 4 := by
      by_contra! hi
      exact full (eq_univ_of_card _ (by rw [Fintype.card_fin]; omega))
    by_cases two : (labels F v z).card = 2
    · rw [if_pos (And.intro two mem)]; omega
    rw [if_pos (show (labels F v z).card = 3 by omega)]
    omega
  have bound := sum_le_sum (s:=univ) fun z _ => unit z
  unfold unframedPairs missesThreeOfFour missesFour
  simp only [sum_add_distrib,sum_const,smul_eq_mul,card_univ,← card_filter,mul_one] at bound
  simpa only [filter_mem_eq_inter,univ_inter] using bound

theorem frame_part_cost (crit : EdgeCritical G 5) (pair : Coupled G F) (le : F ≤ G)
    (clique : ∀ a b, a ≠ b → F.Adj (v a) (v b)) :
    8 * Fintype.card V ≤ 4 * (∑ i, lack F (v i)) + (framePart G F v).card +
      (missesThreeOfFour F v).card + (saturatedTriples G F v).card +
      (missesFour F v).card + 3 * (terminals G F v).card + 12 := by
  have all (k) : Center F v k := clique k
  have r := frame_of_two (fun a b h => le (clique a b h)) (all 0) (all 1) (by decide)
  have cover := r.frame_cover crit pair le all
  have bound := frame_excess crit pair le clique
  omega

theorem four_colorable_part (crit : EdgeCritical G 5) (pair : Coupled G F) (le : F ≤ G)
    (clique : ∀ a b, a ≠ b → F.Adj (v a) (v b)) :
    ∃ W : Finset V, (G.induce (W : Set V)).Colorable 4 ∧
      8 * Fintype.card V ≤ W.card + 4 * (∑ i, lack F (v i)) +
        2 * (missesThreeOfFour F v).card + 4 * (missesFour F v).card + 12 := by
  have all (k) : Center F v k := clique k
  have r := frame_of_two (fun a b h => le (clique a b h)) (all 0) (all 1) (by decide)
  refine ⟨framePart G F v,r.part_colorable crit pair le all,?_⟩
  have upper : saturatedTriples G F v ⊆ missesThreeOfFour F v :=
    fun z hz => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hz).2.1⟩
  have one := card_le_card upper
  have two := card_le_card (terminals_subset crit pair le clique)
  have h := frame_part_cost crit pair le clique
  omega


end Erdos917
