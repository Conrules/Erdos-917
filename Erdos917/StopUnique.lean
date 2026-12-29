import Erdos917.StopCost

/-!
# Two distinct centers would force a continuation at a binary vertex
-/

namespace Erdos917
open SimpleGraph Finset


variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {v : Fin 4 → V}
    {x y z p q : V} {i j k l a b : Fin 4} {f : V → Fin 5} {g : Fin 4 → Fin 5}


set_option maxHeartbeats 700000 in
theorem hit_two_centers : ∀ k l j s t : Fin 4, k ≠ l → k ≠ j → l ≠ j → s ≠ t →
    s ≠ j → t ≠ j → s = k ∨ t = k ∨ s = l ∨ t = l := by
  decide +kernel

open scoped Classical

theorem QuickSource.block (u : QuickSource G F v k z j)
    (w : QuickSource G F v l z j) (ne : k ≠ l) : BlockedColor G F v z j := by
  obtain ⟨b,bk,bl,bj⟩ := other_center k l j
  refine ⟨b,bj,?_⟩
  intro s t st cond f g M
  have touch : s = k ∨ t = k ∨ s = l ∨ t = l := by
    rcases cond with h|h
    · exact hit_two_centers k l j s t ne u.diff w.diff st h.1 h.2
    exact hit_two_centers k l b s t ne bk.symm bl.symm st h.1 h.2
  rcases touch with e|e|e|e
  · subst s
    exact u.avoid _ st _ _ M
  · subst t
    exact u.avoid _ st.symm _ _ M.interchange
  · subst s
    exact w.avoid _ st _ _ M
  subst t
  exact w.avoid _ st.symm _ _ M.interchange

theorem QuickHit.hidden_if_blocked (h : QuickHit G F v k x z j)
    (all : ∀ a, Center F v a) (two : (labels F v z).card = 2)
    (mem : j ∈ labels F v z) (ban : BlockedColor G F v z j) : k ∈ labels F v z := by
  apply mem_labels.mpr
  intro seen
  obtain ⟨p,hp,_,adj⟩ := h.boundary
  obtain ⟨i,hi,diff⟩ : ∃ i ∈ labels F v z, i ≠ j := by
    by_contra! only
    have sub : labels F v z ⊆ {j} := fun a ha => mem_singleton.mpr (only a ha)
    have n := card_le_card sub
    rw [card_singleton] at n
    omega
  have lab := other_label mem hi diff.symm two
  exact h.outside ⟨i,.step hp adj seen lab diff.symm,ban.force all diff lab⟩

/-- Two charges at one binary list have identical centers and colors. -/
theorem QuickHit.unique_binary (h : QuickHit G F v k x z i)
    (w : QuickHit G F v l y z j) (tx : ChainTarget G F v k x)
    (ty : ChainTarget G F v l y) (r : FourFrame G F v) (crit : EdgeCritical G 5)
    (pair : Coupled G F) (le : F ≤ G) (all : ∀ a, Center F v a)
    (two : (labels F v z).card = 2) : k = l ∧ i = j := by
  have u := h.source tx r crit pair all le
  have v' := w.source ty r crit pair all le
  have eq := r.barred_unique crit pair le all two u.miss v'.miss u.bar v'.bar
  subst i
  refine ⟨?_,rfl⟩
  by_contra ne
  have ban := u.block v' ne
  have mk := h.hidden_if_blocked all two u.miss ban
  have ml := w.hidden_if_blocked all two v'.miss ban
  rw [other_label mk u.miss u.diff two,mem_insert,mem_singleton] at ml
  exact ne (ml.resolve_right v'.diff).symm

end Erdos917
