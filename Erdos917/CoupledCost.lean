import Erdos917.SpareLimit

/-!
# Retained four-cliques with coupled endpoint palettes

Write z for the number of vertices missing all four anchors. The
two rounds of private neighbors give 5n ≤ 3 ∑ lack + z + 24.
The new count penalizes a second witness only if some center
actually uses its label.
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {v : Fin 4 → V}

noncomputable def missesFour (F : SimpleGraph V) (v : Fin 4 → V) :=
  univ.filter fun p => labels F v p = univ

@[simp] theorem mem_missesFour {p : V} : p ∈ missesFour F v ↔ ∀ i, ¬F.Adj (v i) p := by
  simp [missesFour,Finset.eq_univ_iff_forall]

omit [Fintype V] in
theorem FourFrame.no_blank (r : FourFrame G F v) (crit : EdgeCritical G 5)
    (pair : Coupled G F) (le : F ≤ G) (all : ∀ k, Center F v k) (p : V) :
    (labels F v p).Nonempty := by
  by_contra no
  have seen (i) : F.Adj (v i) p := by_contra fun bad => no ⟨i,mem_labels.mpr bad⟩
  have out : p ∉ Set.range v := by
    rintro ⟨i,rfl⟩
    exact (seen i).ne rfl
  obtain ⟨f,g,h⟩ := r.list_map crit pair le (all 0) (all 1) (by decide)
  obtain ⟨i,hi,_⟩ := h.list p out (Or.inl (seen 0))
  exact no ⟨i,hi⟩

theorem FourFrame.coupled_point (r : FourFrame G F v) (crit : EdgeCritical G 5)
    (pair : Coupled G F) (le : F ≤ G) (all : ∀ k, Center F v k) (p : V) :
    5 + 2 * (serves G F v p).card + (usedSpare G F v p).card ≤
      3 * (labels F v p).card + (lockLabels G F v p).card + 2 * (cellLabels F v p).card +
      2 * (if p ∈ Set.range v then 1 else 0) + (if labels F v p = univ then 1 else 0) := by
  have pos := card_pos.mpr (r.no_blank crit pair le all p)
  have size := usedSpare_size G F v p
  by_cases one : (labels F v p).card = 1
  · obtain ⟨zero,unit⟩ := r.single_label crit pair.narrow le one
    have none : usedSpare G F v p = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro j hj
      have := (mem_filter.mp (mem_filter.mp hj).1).2.1
      omega
    rw [none,card_empty]
    omega
  by_cases two : (labels F v p).card = 2
  · have sum := r.spare_two crit pair le all two
    by_cases use : (serves G F v p).card = 1
    · have hit := (lock_exists two use).1
      omega
    omega
  by_cases three : (labels F v p).card = 3
  · have sum := r.spare_three crit pair le all three
    omega
  have max := card_le_univ (labels F v p)
  rw [Fintype.card_fin] at max
  have eq : labels F v p = univ := eq_univ_of_card _ (by rw [Fintype.card_fin]; omega)
  rw [if_pos eq]
  omega

theorem coupled_four_cost (crit : EdgeCritical G 5) (pair : Coupled G F) (le : F ≤ G)
    (clique : ∀ a b, a ≠ b → F.Adj (v a) (v b)) :
    5 * Fintype.card V ≤ 3 * (∑ i, lack F (v i)) + (missesFour F v).card + 24 := by
  have all (k) : Center F v k := clique k
  have r := frame_of_two (fun a b h => le (clique a b h)) (all 0) (all 1) (by decide)
  have base := sum_le_sum (s := univ) fun p _ => r.coupled_point crit pair le all p
  have anchors : (∑ p : V, if p ∈ Set.range v then 1 else 0 : ℕ) ≤ 4 := by
    rw [← card_filter]
    have sub : univ.filter (fun p => p ∈ Set.range v) ⊆ univ.image v := by
      intro p hp
      obtain ⟨j,eq⟩ := (mem_filter.mp hp).2
      exact mem_image.mpr ⟨j,mem_univ _,eq⟩
    exact ((card_le_card sub).trans card_image_le).trans (by simp)
  have hidden : (∑ p : V, if labels F v p = univ then 1 else 0 : ℕ) =
      (missesFour F v).card := (card_filter _ _).symm
  simp only [sum_add_distrib,sum_const,smul_eq_mul,card_univ,← mul_sum,label_total,hidden] at base
  have first := r.serves_total crit pair.narrow le
  have second := r.used_total crit pair.narrow le all
  omega

end Erdos917
