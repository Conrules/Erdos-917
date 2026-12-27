import Erdos917.ShoreData

/-!
# Selecting a matching of external private witnesses

We keep the chosen targets and their matched witnesses, so the
costs of both endpoints can be charged on the same edges.
-/

namespace Erdos917
open Finset SimpleGraph
open scoped Classical

variable {V : Type*} {G F : SimpleGraph V} {a : V} {A T X I : Finset V}
    {p : V → V} {m b q : ℕ}

structure PrivateBatch (G F : SimpleGraph V) (a : V) (A T X : Finset V) (p : V → V) : Prop where
  targets : WitnessSet G F a A T
  sub : X ⊆ T
  outside : ∀ x ∈ X, p x ∉ A
  miss : ∀ x ∈ X, ¬F.Adj a (p x)
  edge : ∀ x ∈ X, G.Adj x (p x)
  only : ∀ x ∈ X, ∀ y ∈ T, G.Adj y (p x) → y = x

theorem PrivateBatch.inj (w : PrivateBatch G F a A T X p) : Set.InjOn p X :=
  fun x hx y hy e => w.only y hy x (w.sub hx) (e ▸ w.edge x hx)

theorem PrivateBatch.sep (w : PrivateBatch G F a A T X p) :
    Disjoint A (X.image p) := by
  apply Finset.disjoint_left.mpr
  intro z hz h
  obtain ⟨x,hx,rfl⟩ := mem_image.mp h
  exact w.outside x hx hz

theorem WitnessSet.batch (h : WitnessSet G F a A T) (u : MaxStable G A I)
    (size : (A \ I).card = m) :
    ∃ X p, PrivateBatch G F a A T X p ∧ X.card = T.card - m := by
  have ex (x : V) : ∃ z, x ∈ T →
      ¬F.Adj a z ∧ G.Adj x z ∧ ∀ y ∈ T, G.Adj y z → y = x := by
    by_cases hx : x ∈ T
    · obtain ⟨z,hz⟩ := h.witnesses x hx
      exact ⟨z,fun _ => hz⟩
    exact ⟨x,fun hy => (hx hy).elim⟩
  choose p hp using ex
  let B := T.filter fun x => p x ∈ A
  let f := fun x => if x ∈ I then p x else x
  have notin (x : V) (hx : x ∈ B) : p x ∉ T := by
    have t := (mem_filter.mp hx).1
    exact fun ht => h.ind _ t _ ht (hp x t).2.1
  have inj : Set.InjOn f B := by
    intro x hx y hy eq
    have tx := (mem_filter.mp hx).1
    have ty := (mem_filter.mp hy).1
    unfold f at eq
    split at eq <;> split at eq
    · exact (hp y ty).2.2 _ tx (eq ▸ (hp x tx).2.1)
    · exact (notin x hx (eq.symm ▸ ty)).elim
    · exact (notin y hy (eq ▸ tx)).elim
    exact eq
  have sub : B.image f ⊆ A \ I := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    obtain ⟨tx,px⟩ := mem_filter.mp hx
    unfold f
    split
    · next hi => exact mem_sdiff.mpr ⟨px,fun hu => u.ind _ hi _ hu (hp x tx).2.1⟩
    next hi => exact mem_sdiff.mpr ⟨h.sub tx,hi⟩
  have lo := card_le_card sub
  rw [card_image_iff.mpr inj,size] at lo
  have room : T.card - m ≤ (T \ B).card := by
    have sum : T.card ≤ (T \ B).card + B.card := card_le_card_sdiff_add_card
    omega
  obtain ⟨X,inc,eq⟩ := exists_subset_card_eq room
  have stay : X ⊆ T := inc.trans sdiff_subset
  refine ⟨X,p,⟨h,stay,?_,fun x hx => (hp x (stay hx)).1,
    fun x hx => (hp x (stay hx)).2.1,fun x hx => (hp x (stay hx)).2.2⟩,eq⟩
  intro x hx mem
  exact (mem_sdiff.mp (inc hx)).2 (mem_filter.mpr ⟨stay hx,mem⟩)

theorem ShoreData.batch [Fintype V] (s : ShoreData G F a A m b q) (big : 3 ≤ A.card) (positive : m < A.card-q) :
    ∃ T X p, PrivateBatch G F a A T X p ∧ T.card = A.card-q ∧ X.card = T.card-m := by
  obtain ⟨I,u,size⟩ := s.exactCover big
  obtain ⟨T,h,eq⟩ := s.realized big positive
  obtain ⟨X,p,w,cnt⟩ := h.batch u size
  exact ⟨T,X,p,w,eq,cnt⟩

end Erdos917
