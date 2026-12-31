import Erdos917.CellRepeat

/-!
# Charging three unused center slots for each repeated cell
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {v : Fin 4 → V}
    {x y z p q : V} {i j k l : Fin 4} {f : V → Fin 5} {g : Fin 4 → Fin 5}

theorem FourFrame.repeat_source (r : FourFrame G F v) (crit : EdgeCritical G 5)
    (pair : Coupled G F) (le : F ≤ G) (all : ∀ a, Center F v a)
    (wide : (labels F v z).card ≠ 2) (k : Fin 4) :
    ((repeats G F v z).erase k).card + (stopLabels G F v z k).card ≤
      (sourceLabels G F v z k).card := by
  have disj := (r.repeat_disjoint crit pair le all z k).mono_left (erase_subset k _)
  rw [← card_union_of_disjoint disj]
  apply card_le_card
  intro j m
  apply mem_sourceLabels.mpr
  rcases mem_union.mp m with m|m
  · obtain ⟨jk,hit⟩ := mem_erase.mp m
    exact ⟨repeats_subset G F v z hit,jk.symm,fun eq => (wide eq).elim,
      fun _ kl _ _ w => w.no_repeat kl hit⟩
  obtain ⟨x,t,h⟩ := mem_stopLabels.mp m
  exact (h.source t r crit pair all le).old (fun two => (wide two).elim)

theorem erase_four_sum (s : Finset (Fin 4)) : ∑ k, (s.erase k).card = 3 * s.card := by
  have unit (k) : (s.erase k).card + (if k ∈ s then 1 else 0) = s.card := by
    by_cases hk : k ∈ s
    · rw [if_pos hk,card_erase_add_one hk]
    rw [if_neg hk,erase_eq_of_notMem hk,add_zero]
  have h := sum_congr (s₁:=univ) rfl fun k _ => unit k
  rw [sum_add_distrib,← card_filter,filter_mem_eq_inter,univ_inter,sum_const,card_univ,
    Fintype.card_fin,smul_eq_mul] at h
  omega

theorem FourFrame.repeat_budget (r : FourFrame G F v) (crit : EdgeCritical G 5)
    (pair : Coupled G F) (le : F ≤ G) (all : ∀ a, Center F v a)
    (wide : (labels F v z).card ≠ 2) :
    3 * (repeats G F v z).card + stopCount G F v z ≤ sourceCount G F v z := by
  have h := sum_le_sum (s:=univ) fun k _ => r.repeat_source crit pair le all wide k
  rw [sum_add_distrib,erase_four_sum] at h
  exact h

theorem FourFrame.binary_repeat (r : FourFrame G F v) (crit : EdgeCritical G 5)
    (pair : Coupled G F) (le : F ≤ G) (all : ∀ a, Center F v a)
    (two : (labels F v z).card = 2) :
    (repeats G F v z).card + stopCount G F v z ≤ 1 := by
  have small : (repeats G F v z).card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    exact r.barred_unique crit pair le all two (repeats_subset G F v z hi)
      (repeats_subset G F v z hj) (repeat_barred hi) (repeat_barred hj)
  by_cases empty : (repeats G F v z).card = 0
  · rw [empty,zero_add]
    exact r.binary_stop_one crit pair le all two
  obtain ⟨i,hi⟩ := card_pos.mp (Nat.pos_of_ne_zero empty)
  have zero : stopCount G F v z = 0 := by
    apply sum_eq_zero
    intro k _
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro j hj
    obtain ⟨x,t,h⟩ := mem_stopLabels.mp hj
    have u := h.source t r crit pair all le
    have ij := r.barred_unique crit pair le all two (repeats_subset G F v z hi)
      u.miss (repeat_barred hi) u.bar
    exact Finset.disjoint_left.mp (r.repeat_disjoint crit pair le all z k) hi (ij.symm ▸ hj)
  omega


end Erdos917
