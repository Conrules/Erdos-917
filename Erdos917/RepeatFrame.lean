import Erdos917.RepeatBudget
import Erdos917.FrameCount

/-!
# Repeated contacts are disjoint from uncolored binary lists
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {v : Fin 4 → V}
    {x y z p q : V} {i j k l : Fin 4} {f : V → Fin 5} {g : Fin 4 → Fin 5}

theorem FourFrame.one_repeat_zero (r : FourFrame G F v) (crit : EdgeCritical G 5)
    (pair : Coupled G F) (le : F ≤ G) (all : ∀ a, Center F v a)
    (one : (labels F v z).card = 1) : (repeats G F v z).card = 0 := by
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro i hi
  have mem := repeats_subset G F v z hi
  obtain ⟨j,lab⟩ := card_eq_one.mp one
  rw [lab,mem_singleton] at mem
  subst j
  have hz : Framed G F v z i := by
    by_cases anchor : z ∈ Set.range v
    · obtain ⟨k,rfl⟩ := anchor
      have ki : k = i := by
        by_contra ne
        exact mem_labels.mp (show i ∈ labels F v (v k) by rw [lab]; simp) (all i k (Ne.symm ne))
      exact .inl (congrArg v ki)
    exact .inr (frame_label_cell (mem_cell.mpr ⟨anchor,lab⟩))
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (cellContacts G F v z i).card from
    lt_of_lt_of_le (by decide) (mem_filter.mp hi).2)
  obtain ⟨cell,adj⟩ := mem_filter.mp hx
  exact hz.independent (.inr (frame_label_cell cell)) r crit pair le all adj

theorem repeat_frame (all : ∀ a, Center F v a) (two : (labels F v z).card = 2)
    (hit : j ∈ repeats G F v z) : z ∈ framePart G F v := by
  have mem := repeats_subset G F v z hit
  have n := card_erase_of_mem mem
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < ((labels F v z).erase j).card by omega)
  obtain ⟨ij,mi⟩ := mem_erase.mp hi
  exact mem_filter.mpr ⟨mem_univ _,i,Or.inr
    ((repeat_barred hit).frame_label all ij (other_label mi mem ij two))⟩

theorem FourFrame.binary_slack (r : FourFrame G F v) (crit : EdgeCritical G 5)
    (pair : Coupled G F) (le : F ≤ G) (all : ∀ a, Center F v a)
    (two : (labels F v z).card = 2) :
    (repeats G F v z).card + stopCount G F v z +
      (if z ∈ unframedPairs G F v then 1 else 0) ≤ 1 := by
  by_cases bad : z ∈ unframedPairs G F v
  · rw [if_pos bad]
    have no := (mem_filter.mp bad).2.2
    have zero : (repeats G F v z).card = 0 :=
      card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun _ h => no (repeat_frame all two h))
    by_cases paid : 0 < stopCount G F v z
    · obtain ⟨i,hi⟩ := r.frame_label_of_stop crit pair le all two paid
      exact (no (mem_filter.mpr ⟨mem_univ _,i,Or.inr hi⟩)).elim
    omega
  rw [if_neg bad,add_zero]
  exact r.binary_repeat crit pair le all two


end Erdos917
