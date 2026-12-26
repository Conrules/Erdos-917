import Erdos917.Preferred

/-!
# Picking endpoints without collisions

Any choice of one endpoint per matching edge is injective, and
its image avoids the unused vertices. For a large enough shore,
each matching edge has an endpoint whose neighbors in the other
shore are independent.
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} {A B U : Finset V} {f : V → V} {G F : SimpleGraph V}
    {a b c p q x y : V}

theorem CoverMatch.endpoint (h : CoverMatch G A U f) (hp : p ∈ A \ U)
    (sel : x = p ∨ x = f p) : x ∈ A ∧ x ∉ unused A U f := by
  rcases sel with rfl | rfl
  · exact ⟨(mem_sdiff.mp hp).1,fun hx => (mem_sdiff.mp hp).2 (mem_sdiff.mp hx).1⟩
  · exact ⟨h.stable.sub (h.mate _ hp),fun hx =>
      (mem_sdiff.mp hx).2 (mem_image_of_mem f hp)⟩

theorem CoverMatch.unique_edge (h : CoverMatch G A U f) (hp : p ∈ A \ U)
    (hq : q ∈ A \ U) (sx : x = p ∨ x = f p) (sy : y = q ∨ y = f q) (eq : x = y) :
    p = q := by
  rcases sx with rfl | rfl <;> rcases sy with rfl | rfl
  · exact eq
  · exact ((mem_sdiff.mp hp).2 (eq.symm ▸ h.mate _ hq)).elim
  · exact ((mem_sdiff.mp hq).2 (eq ▸ h.mate _ hp)).elim
  · exact h.inj hp hq eq

theorem CoverMatch.free_subset (h : CoverMatch G A U f) (hx : x ∈ freeQuiet G A B U f) :
    x ∈ quiet G A B :=
  mem_filter.mpr ⟨h.stable.sub (mem_sdiff.mp (mem_filter.mp hx).1).1,(mem_filter.mp hx).2⟩

theorem CoverMatch.quiet_count (h : CoverMatch G A U f) (an : Anchors F a b c A B)
    (crit : EdgeCritical G 5) (le : F ≤ G) (nar : Narrow G F) (large : 3 ≤ A.card) :
    (A \ U).card + (freeQuiet G A B U f).card ≤ (quiet G A B).card := by
  let r (t : V) := if SeesEdge G B t then f t else t
  have opt (t : V) : r t = t ∨ r t = f t := by unfold r; split <;> simp
  have inj : Set.InjOn r (↑(A \ U) : Set V) :=
    fun p hp q hq => h.unique_edge hp hq (opt p) (opt q)
  have quiet_image : (A \ U).image r ⊆ quiet G A B := by
    intro t ht
    obtain ⟨v,hv,rfl⟩ := mem_image.mp ht
    refine mem_filter.mpr ⟨(h.endpoint hv (opt v)).1,?_⟩
    unfold r
    split
    · rename_i seen
      intro both
      exact an.active_independent crit le nar large (mem_sdiff.mp hv).1
        (h.stable.sub (h.mate v hv)) seen both (h.edge v hv)
    · assumption
  have dis : Disjoint ((A \ U).image r) (freeQuiet G A B U f) := by
    apply Finset.disjoint_left.mpr
    intro t ht free
    obtain ⟨v,hv,rfl⟩ := mem_image.mp ht
    exact (h.endpoint hv (opt v)).2 (mem_filter.mp free).1
  have count := card_le_card (union_subset quiet_image
    (show freeQuiet G A B U f ⊆ quiet G A B from fun _ ht => h.free_subset ht))
  rw [card_union_of_disjoint dis,card_image_iff.mpr inj] at count
  exact count

variable [Fintype V]

theorem Preferred.quiet_bound (h : Preferred G A B U f) (an : Anchors F a b c A B)
    (crit : EdgeCritical G 5) (le : F ≤ G) (nar : Narrow G F)
    (large : 3 ≤ A.card) (no : ∀ z ∈ A, ¬F.Adj a z) :
    (A \ U).card + (2 * U.card - lack F a) ≤ (quiet G A B).card :=
  (Nat.add_le_add_left (h.free_bound an crit le nar no) _).trans
    (h.quiet_count an crit le nar large)

end Erdos917
