import Erdos917.StopPairs

/-!
# Two short implications at a binary list
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {v : Fin 4 → V}
    {x y z p q : V} {i j k l a b : Fin 4} {f : V → Fin 5} {g : Fin 4 → Fin 5}


def QuickColor (G F : SimpleGraph V) (v : Fin 4 → V) (p : V) (j : Fin 4) : Prop :=
  ∃ a b, j ≠ a ∧ b ≠ a ∧ ∀ k l, k ≠ l → ClearPair a b j k l →
    ∀ f g, ListMap G F v k l f g → f p = g j

def BlockedColor (G F : SimpleGraph V) (v : Fin 4 → V) (p : V) (a : Fin 4) : Prop :=
  ∃ b, b ≠ a ∧ ∀ k l, k ≠ l → (k ≠ a ∧ l ≠ a ∨ k ≠ b ∧ l ≠ b) →
    ∀ f g, ListMap G F v k l f g → f p ≠ g a

omit [Fintype V] in
theorem QuickColor.barred (h : QuickColor G F v p j) (hp : p ∉ Set.range v)
    (e : G.Adj p z) : Barred G F v z j := by
  obtain ⟨a,b,n,u,w⟩ := h
  exact ⟨a,b,n,u,fun k l kl good f g M same =>
    M.proper p hp z e ((w k l kl good f g M).trans same.symm)⟩

theorem ready_color (all : ∀ k, Center F v k)
    (pos : 0 < (serves G F v p).card + (usedSpare G F v p).card) :
    ∃ a ∈ labels F v p, BlockedColor G F v p a := by
  by_cases hs : 0 < (serves G F v p).card
  · obtain ⟨a,ha⟩ := card_pos.mp hs
    obtain ⟨b,ba,_⟩ := other_center a a a
    exact ⟨a,serves_subset G F v p ha,b,ba,fun _ _ kl _ _ _ M eq =>
      M.free_color kl eq ha⟩
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (usedSpare G F v p).card by omega)
  have ma : a ∈ labels F v p := (mem_sdiff.mp (mem_filter.mp (mem_filter.mp ha).1).1).1
  obtain ⟨q,hq,adj⟩ := usedSpare_adj ha
  have lock := hq
  obtain ⟨b,ba,lab,_⟩ := lock
  refine ⟨a,ma,b,ba,?_⟩
  intro k l kl good f g M eq
  have vis : InView F v k l q := by
    rcases good with ⟨ka,la⟩|⟨kb,lb⟩
    · exact hq.in_view kl ka.symm la.symm
    by_cases ka : k = a
    · exact .inr (label_hit lab lb (by exact fun e => kl (ka.trans e.symm)))
    exact .inl (label_hit lab kb ka)
  exact M.proper _ (hq.out all) _ adj ((M.lock_fixed kl all hq vis).trans eq.symm)

omit [Fintype V] in
theorem BlockedColor.force (h : BlockedColor G F v p a)
    (all : ∀ k, Center F v k) (ja : j ≠ a) (lab : labels F v p = {a,j}) :
    QuickColor G F v p j := by
  obtain ⟨b,ba,ban⟩ := h
  refine ⟨a,b,ja,ba,?_⟩
  intro k l kl good f g M
  have visible : InView F v k l p := by
    rcases good with ⟨ka,la⟩|⟨⟨kj,lj⟩,_⟩
    · by_cases kj : k = j
      · exact .inr (label_hit lab la (fun e => kl (kj.trans e.symm)))
      exact .inl (label_hit lab ka kj)
    by_cases ka : k = a
    · exact .inr (label_hit lab (fun e => kl (ka.trans e.symm)) lj)
    exact .inl (label_hit lab ka kj)
  have two : (labels F v p).card = 2 := by rw [lab,card_pair ja.symm]
  obtain ⟨c,mem,col⟩ := M.list p (nonanchor_of_two all two.ge) visible
  rw [lab,mem_insert,mem_singleton] at mem
  rcases mem with rfl|rfl
  · exact (ban _ _ kl (good.imp_right And.right) f g M col).elim
  exact col
end Erdos917
