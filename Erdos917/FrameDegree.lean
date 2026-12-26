import Erdos917.FramePoint

/-!
# Missing degrees of the four anchors

The two-center estimate also applies when the edge opposite
the centers is present only in the original graph. For a fully
retained clique the overlap correction disappears.
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {v : Fin 4 → V}
    {i j : Fin 4}

theorem FourFrame.degree_cost (r : FourFrame G F v) (crit : EdgeCritical G 5)
    (nar : Narrow G F) (le : F ≤ G) :
    3 * Fintype.card V ≤ 2 * (∑ i, lack F (v i)) + (univ.filter (Escapes F v)).card + 15 := by
  have base := sum_le_sum (s := univ) fun p _ => r.point_cost crit nar le p
  have anchors : (∑ p : V, if p ∈ Set.range v then 1 else 0 : ℕ) ≤ 4 := by
    rw [← card_filter]
    have sub : univ.filter (fun p => p ∈ Set.range v) ⊆ univ.image v := by
      intro p hp
      obtain ⟨j,eq⟩ := (mem_filter.mp hp).2
      exact mem_image.mpr ⟨j,mem_univ _,eq⟩
    exact ((card_le_card sub).trans card_image_le).trans (by simp)
  have blanks : (∑ p, if labels F v p = ∅ then 3 else 0 : ℕ) ≤ 3 := by
    have one : (univ.filter fun p => labels F v p = ∅).card ≤ 1 := by
      apply card_le_one.mpr
      exact fun x hx y hy =>
        r.blank_unique crit nar le (mem_filter.mp hx).2 (mem_filter.mp hy).2
    rw [← sum_filter,sum_const,smul_eq_mul]
    omega
  simp only [sum_add_distrib,sum_const,smul_eq_mul,card_univ,← mul_sum,label_total] at base
  rw [card_filter]
  have pay := r.serves_total crit nar le
  omega

/-- A clique of the original graph with the five indicated edges retained. -/
theorem two_center_cost (crit : EdgeCritical G 5) (nar : Narrow G F) (le : F ≤ G)
    (clique : ∀ a b, a ≠ b → G.Adj (v a) (v b))
    (hi : Center F v i) (hj : Center F v j) (ne : i ≠ j) :
    3 * Fintype.card V ≤ 2 * (∑ a, lack F (v a)) + overlap F (v i) (v j) + 15 := by
  have sub : univ.filter (Escapes F v) ⊆ absent F (v i) ∩ absent F (v j) := by
    intro p hp
    have m := (mem_filter.mp hp).2.2
    exact mem_inter.mpr ⟨(mem_absent F).mpr (m i hi),(mem_absent F).mpr (m j hj)⟩
  have count := card_le_card sub
  have pay := (frame_of_two clique hi hj ne).degree_cost crit nar le
  unfold overlap
  omega

/-- In a retained clique all four indices are centers. -/
theorem four_center_cost (crit : EdgeCritical G 5) (nar : Narrow G F) (le : F ≤ G)
    (clique : ∀ a b, a ≠ b → F.Adj (v a) (v b)) :
    3 * Fintype.card V ≤ 2 * (∑ a, lack F (v a)) + 15 := by
  have all (k) : Center F v k := clique k
  have r := frame_of_two (fun a b h => le (clique a b h)) (all 0) (all 1) (by decide)
  have empty : univ.filter (Escapes F v) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨two,miss⟩ := (mem_filter.mp hp).2
    have full : labels F v p = univ :=
      eq_univ_of_forall fun k => mem_labels.mpr (miss k (all k))
    rw [full,card_univ,Fintype.card_fin] at two
    omega
  have pay := r.degree_cost crit nar le
  simpa only [empty,card_empty,Nat.add_zero] using pay

end Erdos917
