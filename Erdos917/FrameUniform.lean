import Erdos917.FrameMeet

/-!
# A simultaneous partial four-coloring from different deletion maps
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {v : Fin 4 → V}
    {x y z p q : V} {i j k l : Fin 4} {f : V → Fin 5} {g : Fin 4 → Fin 5}

def FixedAt (G F : SimpleGraph V) (v : Fin 4 → V) (x : V) (i k l : Fin 4) : Prop :=
  ∀ f g, ListMap G F v k l f g → f x = g i

structure FrameLabel (G F : SimpleGraph V) (v : Fin 4 → V) (x : V) (i : Fin 4) : Prop where
  out : x ∉ Set.range v
  miss : i ∈ labels F v x
  maps : (∃ k, i ≠ k ∧ ∀ l, k ≠ l → FixedAt G F v x i k l) ∨
    ∃ j a b, i ≠ j ∧ j ≠ a ∧ b ≠ a ∧ ∀ k l, k ≠ l → OpenPair i j a b k l →
      FixedAt G F v x i k l

omit [Fintype V] in
theorem FixedAt.swap (hx : FixedAt G F v x i k l) : FixedAt G F v x i l k :=
  fun f g m => hx f g m.interchange

omit [Fintype V] in
theorem FrameLabel.at_center (hx : FrameLabel G F v x i) (k : Fin 4) :
    ∃ l, k ≠ l ∧ FixedAt G F v x i k l := by
  rcases hx.maps with ⟨a,_,h⟩|⟨j,a,b,ij,ja,ba,h⟩
  · by_cases same : a = k
    · subst a
      obtain ⟨l,lk,_,_⟩ := other_center k k k
      exact ⟨l,lk.symm,h l lk.symm⟩
    exact ⟨a,Ne.symm same,(h k same).swap⟩
  obtain ⟨l,kl,op⟩ := open_pair_star i j a b k ij ja ba
  exact ⟨l,kl,h k l kl op⟩

omit [Fintype V] in
theorem FrameLabel.meet (hx : FrameLabel G F v x i) (hy : FrameLabel G F v y i) :
    ∃ k l, k ≠ l ∧ FixedAt G F v x i k l ∧ FixedAt G F v y i k l := by
  rcases hx.maps with ⟨k,_,h⟩|⟨j,a,b,ij,ja,ba,h⟩
  · obtain ⟨l,kl,g⟩ := hy.at_center k
    exact ⟨k,l,kl,h l kl,g⟩
  rcases hy.maps with ⟨k,_,g⟩|⟨s,c,d,is',sc,dc,g⟩
  · obtain ⟨l,kl,w⟩ := hx.at_center k
    exact ⟨k,l,kl,w,g l kl⟩
  obtain ⟨k,l,kl,left,right⟩ := open_pair_meet i j a b s c d ij ja ba is' sc dc
  exact ⟨k,l,kl,h k l kl left,g k l kl right⟩

omit [Fintype V] in
theorem FrameLabel.independent (hx : FrameLabel G F v x i) (hy : FrameLabel G F v y i)
    (r : FourFrame G F v) (crit : EdgeCritical G 5) (pair : Coupled G F) (le : F ≤ G)
    (all : ∀ a, Center F v a) : ¬G.Adj x y := by
  obtain ⟨k,l,kl,h,w⟩ := hx.meet hy
  obtain ⟨f,g,m⟩ := r.list_map crit pair le (all k) (all l) kl
  intro e
  exact m.proper x hx.out y e ((h _ _ m).trans (w _ _ m).symm)


end Erdos917
