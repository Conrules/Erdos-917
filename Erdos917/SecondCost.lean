import Erdos917.Relay

/-!
# Combining the first and second private witnesses

For a fully retained clique, a two-label vertex used in the first
count creates a new obligation in the second. The resulting finite
bound on the sum of the missing degrees has leading term 8n/5.
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {v : Fin 4 → V}
    {p : V}

theorem spare_card (G F : SimpleGraph V) (v : Fin 4 → V) (p : V) :
    (spare G F v p).card + (serves G F v p).card ≤ (labels F v p).card := by
  have sub : spare G F v p ⊆ labels F v p \ serves G F v p := filter_subset _ _
  exact (Nat.add_le_add_right (card_le_card sub) _).trans_eq
    (card_sdiff_add_card_eq_card (serves_subset G F v p))

theorem lock_exists (two : (labels F v p).card = 2) (one : (serves G F v p).card = 1) :
    1 ≤ (lockLabels G F v p).card ∧ (spare G F v p).card = 0 := by
  obtain ⟨i,eq⟩ := card_eq_one.mp one
  have hi : i ∈ serves G F v p := eq.symm ▸ mem_singleton_self i
  have ci := serves_subset G F v p hi
  have h : ∃ j ∈ labels F v p, j ≠ i := by
    by_contra! bad
    have sub : labels F v p ⊆ {i} := fun j hj => mem_singleton.mpr (bad j hj)
    have := card_le_card sub
    rw [card_singleton,two] at this
    omega
  obtain ⟨j,hj,ne⟩ := h
  have mem : j ∈ lockLabels G F v p :=
    mem_filter.mpr ⟨mem_univ _,i,ne.symm,other_label ci hj ne.symm two,hi⟩
  refine ⟨card_pos.mpr ⟨j,mem⟩,card_eq_zero.mpr ?_⟩
  exact eq_empty_iff_forall_notMem.mpr fun a ha =>
    (show serves G F v p ≠ ∅ from Finset.nonempty_iff_ne_empty.mp ⟨i,hi⟩)
      ((mem_filter.mp ha).2.2 two)

theorem FourFrame.lock_point (r : FourFrame G F v) (crit : EdgeCritical G 5)
    (nar : Narrow G F) (le : F ≤ G) (all : ∀ k, Center F v k) (p : V) :
    8 + 3 * (serves G F v p).card + (spare G F v p).card ≤
      5 * (labels F v p).card + (lockLabels G F v p).card + 3 * (cellLabels F v p).card +
      3 * (if p ∈ Set.range v then 1 else 0) + (if labels F v p = ∅ then 8 else 0) := by
  have pay := spare_card G F v p
  by_cases empty : labels F v p = ∅
  · rw [if_pos empty]
    have := card_eq_zero.mpr empty
    omega
  by_cases one : (labels F v p).card = 1
  · obtain ⟨zero,unit⟩ := r.single_label crit nar le one
    have no : spare G F v p = ∅ := eq_empty_iff_forall_notMem.mpr fun j hj => by
      have := (mem_filter.mp hj).2.1
      omega
    rw [no,card_empty]
    omega
  have non := Finset.nonempty_iff_ne_empty.mpr empty
  have pos := card_pos.mpr non
  by_cases full : 4 ≤ (labels F v p).card
  · omega
  obtain ⟨k,hk⟩ : ∃ k, F.Adj (v k) p := by
    by_contra! bad
    have eq : labels F v p = univ := eq_univ_of_forall fun a => mem_labels.mpr (bad a)
    simp [eq] at full
  have lt := r.capacity crit nar le (all k) hk non
  by_cases two : (labels F v p).card = 2
  · by_cases use : (serves G F v p).card = 1
    · obtain ⟨hit,no⟩ := lock_exists two use
      omega
    omega
  omega

theorem retained_four_cost (crit : EdgeCritical G 5) (nar : Narrow G F) (le : F ≤ G)
    (clique : ∀ a b, a ≠ b → F.Adj (v a) (v b)) :
    8 * Fintype.card V ≤ 5 * (∑ a, lack F (v a)) + 44 := by
  have all (k) : Center F v k := clique k
  have r := frame_of_two (fun a b h => le (clique a b h)) (all 0) (all 1) (by decide)
  have base := sum_le_sum (s := univ) fun p _ => r.lock_point crit nar le all p
  have anchors : (∑ p : V, if p ∈ Set.range v then 1 else 0 : ℕ) ≤ 4 := by
    rw [← card_filter]
    have sub : univ.filter (fun p => p ∈ Set.range v) ⊆ univ.image v := by
      intro p hp
      obtain ⟨j,eq⟩ := (mem_filter.mp hp).2
      exact mem_image.mpr ⟨j,mem_univ _,eq⟩
    exact ((card_le_card sub).trans card_image_le).trans (by simp)
  have blanks : (∑ p, if labels F v p = ∅ then 8 else 0 : ℕ) ≤ 8 := by
    have one : (univ.filter fun p => labels F v p = ∅).card ≤ 1 := by
      apply card_le_one.mpr
      exact fun x hx y hy =>
        r.blank_unique crit nar le (mem_filter.mp hx).2 (mem_filter.mp hy).2
    rw [← sum_filter,sum_const,smul_eq_mul]
    omega
  simp only [sum_add_distrib,sum_const,smul_eq_mul,card_univ,← mul_sum,label_total] at base
  have first := r.serves_total crit nar le
  have second := r.spare_total crit nar le all
  omega

end Erdos917
