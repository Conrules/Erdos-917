import Erdos917.StopAgree

/-!
# Restoring only those forced colors with short justifications
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {v : Fin 4 → V}
    {x y z p q : V} {i j k l a b : Fin 4} {f : V → Fin 5} {g : Fin 4 → Fin 5}


structure QuickHit (G F : SimpleGraph V) (v : Fin 4 → V) (k : Fin 4) (x z : V)
    (j : Fin 4) : Prop where
  boundary : ∃ p, ChainColor G F v k x p j ∧ QuickColor G F v p j ∧ G.Adj p z
  outside : ¬ ∃ i, ChainColor G F v k x z i ∧ QuickColor G F v z i
  witness : ∃ f : V → Fin 5, ProperOff G (v k) x f ∧ f z = f (v j)

theorem FourFrame.quick_hit (r : FourFrame G F v) (crit : EdgeCritical G 5)
    (pair : Coupled G F) (le : F ≤ G) (all : ∀ a, Center F v a)
    (t : ChainTarget G F v k x) (one : (labels F v x).card = 1) :
    ∃ z j, QuickHit G F v k x z j := by
  obtain ⟨f,off⟩ := colorable_delete_iff.mp (crit.erase (le t.seen))
  obtain ⟨l,lk,_,_⟩ := other_center k k k
  obtain ⟨h,g,M⟩ := r.list_map crit pair le (all k) (all l) lk.symm
  let S (u : V) := ∃ i, ChainColor G F v k x u i ∧ QuickColor G F v u i
  have root : S x := by
    obtain ⟨i,free⟩ := t.free
    exact ⟨i,.start free,t.start_quick one free⟩
  have cap (u) : ∃ i, S u → ChainColor G F v k x u i ∧ QuickColor G F v u i := by
    by_cases m : S u
    · obtain ⟨i,hi⟩ := m
      exact ⟨i,fun _ => hi⟩
    exact ⟨0,fun e => (m e).elim⟩
  choose label mark using cap
  by_contra none
  have boundary (u w) (edge : G.Adj u w) (hu : S u) (hw : ¬ S w)
      (eq : f (v (label u)) = f w) : False :=
    none ⟨w,label u,⟨⟨u,(mark u hu).1,(mark u hu).2,edge⟩,hw,f,off,eq.symm⟩⟩
  apply crit.obstructed
  refine ⟨Coloring.mk (fun u => if S u then f (v (label u)) else f u) ?_⟩
  intro u w edge eq
  by_cases hu : S u
  · by_cases hw : S w
    · rw [if_pos hu,if_pos hw] at eq
      have ll : label u = label w := r.anchor_colors t.out off eq
      have left := (mark u hu).1.color t all M lk.symm
      have right := (mark w hw).1.color t all M lk.symm
      rw [ll] at left
      exact M.proper _ ((mark u hu).1.out t all) _ edge (left.trans right.symm)
    rw [if_pos hu,if_neg hw] at eq
    exact boundary u w edge hu hw eq
  by_cases hw : S w
  · rw [if_neg hu,if_pos hw] at eq
    exact boundary w u edge.symm hw hu eq.symm
  rw [if_neg hu,if_neg hw] at eq
  rcases Sym2.eq_iff.mp (off edge eq) with hit|hit
  · exact hw (hit.2.symm ▸ root)
  exact hu (hit.1.symm ▸ root)

theorem QuickHit.incompatible (h : QuickHit G F v k x z j) (u : QuickHit G F v k y z j)
    (r : FourFrame G F v) (nar : Narrow G F) (le : F ≤ G) (hk : Center F v k)
    (tx : ChainTarget G F v k x) (ty : ChainTarget G F v k y)
    (order : (labels F v x).card ≤ (labels F v y).card) : x = y := by
  by_contra ne
  obtain ⟨p,hp,_,adj⟩ := h.boundary
  obtain ⟨f,off,same⟩ := u.witness
  have py : p ≠ y := by
    intro e
    obtain hx|two := (hp.data tx).2.2
    · exact ne (hx.symm.trans e)
    rw [e] at two
    have := ty.width
    omega
  have eq := hp.preserved r nar le hk tx ty ne order off
  exact off.validAt ⟨(hp.data tx).1.ne.symm,py⟩ adj (eq.trans same.symm)

end Erdos917