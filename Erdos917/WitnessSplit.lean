import Erdos917.WitnessBill

/-!
# Split a private matching according to the anchor seen by its witness
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {a b c x y : V}
    {A T X D P : Finset V} {p : V → V} {α β d k t h L H r : ℝ}

omit [Fintype V] in
theorem PrivateBatch.restrict (s : PrivateBatch G F a A T X p) {E : Finset V} (sub : E ⊆ X) :
    PrivateBatch G F a A T E p :=
  ⟨s.targets,sub.trans s.sub,fun x hx => s.outside x (sub hx),fun x hx => s.miss x (sub hx),
    fun x hx => s.edge x (sub hx),fun x hx => s.only x (sub hx)⟩

theorem PrivateBatch.split_views (s : PrivateBatch G F a (shore F a b c) T X p) :
    ∃ E J : Finset V, E ⊆ X ∧ J ⊆ X ∧
      X.card ≤ E.card+J.card+(missesThree F a b c).card+1 ∧
      E.card+J.card ≤ X.card ∧
      E.image p ⊆ singleView F b c a ∧ J.image p ⊆ singleView F c a b := by
  let E := X.filter fun x => p x ∈ singleView F b c a
  let J := X.filter fun x => p x ∈ singleView F c a b
  have el : E ⊆ X := filter_subset _ _
  have jr : J ⊆ X := filter_subset _ _
  have first (x) (hx : x ∈ E) : p x ∈ singleView F b c a := (mem_filter.mp hx).2
  have second (x) (hx : x ∈ J) : p x ∈ singleView F c a b := (mem_filter.mp hx).2
  have both := union_subset el jr
  have dis : Disjoint E J := Finset.disjoint_left.mpr fun x hx hy =>
    (mem_singleView.mp (first x hx)).2.1 (mem_singleView.mp (second x hy)).1
  refine ⟨E,J,el,jr,?_,?_,?_,?_⟩
  · have sub : (X \ (E ∪ J)).image p ⊆ insert a (missesThree F a b c) := by
      intro z hz
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
      obtain ⟨hx,neg⟩ := mem_sdiff.mp hx
      have miss := s.miss x hx
      have out := s.outside x hx
      simp only [E,J,mem_union,mem_filter,mem_singleView,hx,mem_insert,mem_missesThree,
        mem_shore,ne_eq] at neg out ⊢
      tauto
    have cnt := (card_le_card sub).trans (card_insert_le _ _)
    rw [card_image_iff.mpr (s.inj.mono (show (↑(X \ (E ∪ J)) : Set V) ⊆ ↑X from
      fun _ hz => (mem_sdiff.mp hz).1))] at cnt
    have val := card_sdiff_add_card_eq_card both
    rw [card_union_of_disjoint dis] at val
    omega
  · rw [← card_union_of_disjoint dis]
    exact card_le_card both
  · intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact first x hx
  intro z hz
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  exact second x hx

end Erdos917
