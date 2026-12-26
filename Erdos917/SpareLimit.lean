import Erdos917.AnchorLists
import Erdos917.UsedSpare

/-!
# A missing label left free by both counts

At a point q, take an anchor edge whose first endpoint sees q.
Its second endpoint either sees q or has a label already occupied
by a neighbor from a single-label cell. The label assigned to q
by the corresponding list coloring differs from both endpoints.
It cannot be used to witness a locked vertex either.
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {v : Fin 4 → V}
    {q : V} {k l : Fin 4}

omit [Fintype V] in
theorem nonanchor_of_two (all : ∀ a, Center F v a) (two : 2 ≤ (labels F v q).card) :
    q ∉ Set.range v := by
  rintro ⟨i,rfl⟩
  have sub : labels F v (v i) ⊆ {i} := by
    intro a ha
    exact mem_singleton.mpr (by_contra fun ne => mem_labels.mp ha (all a i ne))
  have bound := card_le_card sub
  rw [card_singleton] at bound
  omega

theorem FourFrame.spare_gap (r : FourFrame G F v) (crit : EdgeCritical G 5)
    (pair : Coupled G F) (le : F ≤ G) (all : ∀ a, Center F v a)
    (two : 2 ≤ (labels F v q).card) (edge : F.Adj (v k) q) (ne : k ≠ l)
    (alt : F.Adj (v l) q ∨ l ∈ serves G F v q) :
    (usedSpare G F v q).card + (serves G F v q).card < (labels F v q).card := by
  obtain ⟨f,g,h⟩ := r.list_map crit pair le (all k) (all l) ne
  obtain ⟨j,hj,col⟩ := h.list q (nonanchor_of_two all two) (Or.inl edge)
  have free := h.free_color ne col
  have jk : j ≠ k := fun eq => mem_labels.mp hj (eq.symm ▸ edge)
  have jl : j ≠ l := by
    rintro rfl
    exact alt.elim (mem_labels.mp hj) free
  have no : j ∉ usedSpare G F v q := by
    intro mem
    obtain ⟨p,hp,pq⟩ := usedSpare_adj mem
    have same := h.lock_fixed ne all hp (hp.in_view ne jk jl)
    exact h.proper _ (hp.out all) _ pq (same.trans col.symm)
  have sub : insert j (usedSpare G F v q) ⊆ labels F v q \ serves G F v q := by
    refine insert_subset (mem_sdiff.mpr ⟨hj,free⟩) ?_
    exact fun _ hx => (mem_filter.mp (mem_filter.mp hx).1).1
  have inc := (Nat.add_le_add_right (card_le_card sub) _).trans_eq
    (card_sdiff_add_card_eq_card (serves_subset G F v q))
  rw [card_insert_of_notMem no] at inc
  omega

omit [Fintype V] in
theorem visible_sum (F : SimpleGraph V) (v : Fin 4 → V) (q : V) :
    (visible F v q).card + (labels F v q).card = 4 := by
  unfold visible labels
  rw [card_filter_add_card_filter_not,card_univ,Fintype.card_fin]

theorem FourFrame.spare_two (r : FourFrame G F v) (crit : EdgeCritical G 5)
    (pair : Coupled G F) (le : F ≤ G) (all : ∀ a, Center F v a)
    (two : (labels F v q).card = 2) :
    (usedSpare G F v q).card + (serves G F v q).card ≤ 1 := by
  have cnt := visible_sum F v q
  obtain ⟨k,hk,l,hl,ne⟩ := one_lt_card.mp (show 1 < (visible F v q).card by omega)
  have gap := r.spare_gap crit pair le all two.ge (mem_visible.mp hk) ne
    (Or.inl (mem_visible.mp hl))
  omega

theorem FourFrame.spare_three (r : FourFrame G F v) (crit : EdgeCritical G 5)
    (pair : Coupled G F) (le : F ≤ G) (all : ∀ a, Center F v a)
    (three : (labels F v q).card = 3) :
    (usedSpare G F v q).card + 2 * (serves G F v q).card ≤ 4 := by
  have cnt := visible_sum F v q
  obtain ⟨k,hk⟩ := card_pos.mp (show 0 < (visible F v q).card by omega)
  rcases eq_empty_or_nonempty (serves G F v q) with none | ⟨l,hl⟩
  · have size := usedSpare_size G F v q
    rw [none,card_empty] at size ⊢
    omega
  have ne : k ≠ l := fun eq => mem_labels.mp (serves_subset G F v q hl)
    (eq ▸ mem_visible.mp hk)
  have gap := r.spare_gap crit pair le all (by omega : 2 ≤ (labels F v q).card)
    (mem_visible.mp hk) ne (Or.inr hl)
  omega

end Erdos917
