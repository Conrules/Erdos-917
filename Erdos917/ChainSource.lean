import Erdos917.ChainTarget

/-!
# Charging a target to an exterior vertex and a color

Restore every color forced by a target. An obstruction to restoration
must be outside the visible binary lists. The same obstruction cannot
pay for two targets at a fixed center.
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {v : Fin 4 → V}
    {x y z p : V} {j k : Fin 4} {f : V → Fin 5}

/-- An active exterior obstruction to restoring the target. -/
structure ChainHit (G F : SimpleGraph V) (v : Fin 4 → V) (k : Fin 4) (x z : V)
    (j : Fin 4) : Prop where
  boundary : ∃ p, ChainColor G F v k x p j ∧ G.Adj p z
  outside : ¬ ∃ i, ChainColor G F v k x z i
  witness : ∃ f : V → Fin 5, ProperOff G (v k) x f ∧ f z = f (v j)

/-- The constraints used to count exterior obstructions at a vertex. -/
structure ChainSource (G F : SimpleGraph V) (v : Fin 4 → V) (k : Fin 4)
    (z : V) (j : Fin 4) : Prop where
  miss : j ∈ labels F v z
  diff : k ≠ j
  hidden : (labels F v z).card = 2 → ¬ F.Adj (v k) z
  avoid : ∀ l, k ≠ l → ∀ (f : V → Fin 5) (g : Fin 4 → Fin 5),
    ListMap G F v k l f g → f z ≠ g j

theorem FourFrame.chain_hit (r : FourFrame G F v) (crit : EdgeCritical G 5)
    (pair : Coupled G F) (le : F ≤ G) (all : ∀ a, Center F v a)
    (t : ChainTarget G F v k x) :
    ∃ z j, ChainHit G F v k x z j := by
  obtain ⟨f,off⟩ := colorable_delete_iff.mp (crit.erase (le t.seen))
  obtain ⟨l,lk,_,_⟩ := other_center k k k
  obtain ⟨h,g,M⟩ := r.list_map crit pair le (all k) (all l) lk.symm
  let S (u : V) := ∃ i, ChainColor G F v k x u i
  have root : S x := by
    obtain ⟨i,free⟩ := t.free
    exact ⟨i,.start free⟩
  have cap (u) : ∃ i, S u → ChainColor G F v k x u i := by
    by_cases m : S u
    · obtain ⟨i,hi⟩ := m
      exact ⟨i,fun _ => hi⟩
    exact ⟨0,fun e => (m e).elim⟩
  choose label mark using cap
  by_contra none
  have boundary (u w) (edge : G.Adj u w) (hu : S u) (hw : ¬ S w)
      (eq : f (v (label u)) = f w) : False :=
    none ⟨w,label u,⟨⟨u,mark u hu,edge⟩,hw,f,off,eq.symm⟩⟩
  apply crit.obstructed
  refine ⟨Coloring.mk (fun u => if S u then f (v (label u)) else f u) ?_⟩
  intro u w edge eq
  by_cases hu : S u
  · by_cases hw : S w
    · rw [if_pos hu,if_pos hw] at eq
      have ll : label u = label w := r.anchor_colors t.out off eq
      have left := (mark u hu).color t all M lk.symm
      have right := (mark w hw).color t all M lk.symm
      rw [ll] at left
      exact M.proper _ ((mark u hu).out t all) _ edge (left.trans right.symm)
    rw [if_pos hu,if_neg hw] at eq
    exact boundary u w edge hu hw eq
  by_cases hw : S w
  · rw [if_neg hu,if_pos hw] at eq
    exact boundary w u edge.symm hw hu eq.symm
  rw [if_neg hu,if_neg hw] at eq
  rcases Sym2.eq_iff.mp (off edge eq) with hit|hit
  · exact hw (hit.2.symm ▸ root)
  exact hu (hit.1.symm ▸ root)

theorem ChainHit.source (h : ChainHit G F v k x z j) (t : ChainTarget G F v k x)
    (r : FourFrame G F v) (all : ∀ a, Center F v a) (le : F ≤ G) : ChainSource G F v k z j := by
  obtain ⟨p,hp,adj⟩ := h.boundary
  obtain ⟨f,off,same⟩ := h.witness
  have kj : k ≠ j := fun e => mem_labels.mp (hp.data t).2.1 (e ▸ (hp.data t).1)
  have mem : j ∈ labels F v z :=
    mem_labels.mpr (fun e => off.validAt ⟨fun a => kj (r.inj a.symm),fun a => t.out ⟨j,a⟩⟩ (le e) same.symm)
  refine ⟨mem,kj,?_,?_⟩
  · intro two seen
    obtain ⟨i,hi,diff⟩ : ∃ i ∈ labels F v z, i ≠ j := by
      by_contra! e
      have sub : labels F v z ⊆ {j} := fun i hi => mem_singleton.mpr (e i hi)
      have n := card_le_card sub
      rw [card_singleton] at n
      omega
    exact h.outside ⟨i,.step hp adj seen (other_label mem hi diff.symm two) diff.symm⟩
  intro l kl c g M eq
  exact M.proper _ (hp.out t all) _ adj ((hp.color t all M kl).trans eq.symm)

theorem ChainHit.incompatible (h : ChainHit G F v k x z j) (u : ChainHit G F v k y z j)
    (r : FourFrame G F v) (nar : Narrow G F) (le : F ≤ G) (hk : Center F v k)
    (tx : ChainTarget G F v k x) (ty : ChainTarget G F v k y)
    (order : (labels F v x).card ≤ (labels F v y).card) : x = y := by
  by_contra ne
  obtain ⟨p,hp,adj⟩ := h.boundary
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