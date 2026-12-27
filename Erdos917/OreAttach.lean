import Erdos917.Core

/-!
# A five-vertex extension of a six-critical graph

Delete an edge xy, insert a new clique on five vertices, attach its
vertex 0 to y, and attach the other four vertices to x. This is an
Ore composition with a six-clique. It changes the parity of the order
and keeps every vertex incident with a critical edge.
-/

namespace Erdos917.Construction
open SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {x y : V}

def port (x y : V) (i : Fin 5) := if i = 0 then y else x

def attach (G : SimpleGraph V) (x y : V) : SimpleGraph (V ⊕ Fin 5) where
  Adj
    | .inl u, .inl v => (G.deleteEdges {s(x,y)}).Adj u v
    | .inl u, .inr i => u = port x y i
    | .inr i, .inl u => u = port x y i
    | .inr i, .inr j => i ≠ j
  symm := by
    constructor
    rintro (u|u) (v|v) e
    · exact (show (G.deleteEdges {s(x,y)}).Adj u v from e).symm
    · exact e
    · exact e
    exact Ne.symm e
  loopless := by
    constructor
    rintro (u|u)
    · exact (G.deleteEdges {s(x,y)}).loopless.irrefl u
    exact fun h => h rfl

theorem port_eq {C : Type*} {f : V → C} (e : f x = f y) (i : Fin 5) :
    f (port x y i) = f x := by
  unfold port
  split
  · exact e.symm
  rfl

theorem attach_obstruction (x y : V) (g : ¬ G.Colorable 5) :
    ¬ (attach G x y).Colorable 5 := by
  rintro ⟨c⟩
  let f (u : V) := c (.inl u)
  let p (i : Fin 5) := c (.inr i)
  have inj : Function.Injective p := by
    intro i j eq
    by_contra ne
    exact c.valid (show (attach G x y).Adj (.inr i) (.inr j) from ne) eq
  have off : ProperOff G x y f := by
    intro u v uv same
    by_contra ne
    exact c.valid (show (attach G x y).Adj (.inl u) (.inl v) from
      deleteEdges_adj.mpr ⟨uv,ne⟩) same
  obtain ⟨i,hi⟩ := Finite.surjective_of_injective inj (f x)
  exact c.valid (show (attach G x y).Adj (.inl (port x y i)) (.inr i) from rfl)
    ((port_eq (off.conflict g) i).trans hi.symm)

theorem attach_old (g : EdgeCritical G 5) (xy : G.Adj x y) {u v : V}
    (e : (G.deleteEdges {s(x,y)}).Adj u v) :
    ∃ c : V ⊕ Fin 5 → Fin 5, ProperOff (attach G x y) (.inl u) (.inl v) c := by
  obtain ⟨uv,other⟩ := deleteEdges_adj.mp e
  obtain ⟨f,hf⟩ := colorable_delete_iff.mp (g.erase uv)
  have diff : f x ≠ f y := fun h => other (hf xy h).symm
  let p := Equiv.swap (0 : Fin 5) (f x)
  have sep (i : Fin 5) : f (port x y i) ≠ p i := by
    have at0 : p 0 = f x := Equiv.swap_apply_left _ _
    by_cases a : i = 0
    · rw [a,at0]
      exact diff.symm
    simp only [port,if_neg a]
    exact fun eq => a (p.injective (eq.symm.trans at0.symm))
  refine ⟨Sum.elim f p,?_⟩
  rintro (a|a) (b|b) adj eq
  · rcases Sym2.eq_iff.mp (hf (deleteEdges_adj.mp adj).1 eq) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · rfl
    exact Sym2.eq_swap
  · change a = port x y b at adj
    subst a
    exact (sep b eq).elim
  · change b = port x y a at adj
    subst b
    exact (sep a eq.symm).elim
  exact (adj (p.injective eq)).elim

theorem attach_link (g : EdgeCritical G 5) (xy : G.Adj x y) (i : Fin 5) :
    ∃ c : V ⊕ Fin 5 → Fin 5, ProperOff (attach G x y) (.inl (port x y i)) (.inr i) c := by
  obtain ⟨f,hf⟩ := colorable_delete_iff.mp (g.erase xy)
  let p := Equiv.swap i (f x)
  have sep (a : V) (j : Fin 5) (portj : a = port x y j) (same : f a = p j) : j = i := by
    rw [portj,port_eq (hf.conflict g.obstructed)] at same
    exact p.injective (same.symm.trans (Equiv.swap_apply_left i (f x)).symm)
  refine ⟨Sum.elim f p,?_⟩
  rintro (a|a) (b|b) adj eq
  · obtain ⟨ab,ne⟩ := deleteEdges_adj.mp adj
    exact (ne (hf ab eq)).elim
  · obtain rfl := sep a b adj eq
    exact Sym2.eq_iff.mpr (Or.inl ⟨congrArg Sum.inl adj,rfl⟩)
  · obtain rfl := sep b a adj eq.symm
    exact Sym2.eq_iff.mpr (Or.inr ⟨rfl,congrArg Sum.inl adj⟩)
  exact (adj (p.injective eq)).elim

theorem attach_clique (g : EdgeCritical G 5) (xy : G.Adj x y) {i j : Fin 5} (ij : i ≠ j) :
    ∃ c : V ⊕ Fin 5 → Fin 5, ProperOff (attach G x y) (.inr i) (.inr j) c := by
  obtain ⟨f,hf⟩ := colorable_delete_iff.mp (g.erase xy)
  let p := Equiv.swap i (f x)
  let q (k : Fin 5) := if k = i then j else k
  have sep (a : V) (k : Fin 5) (pa : a = port x y k) (same : f a = p (q k)) : False := by
    rw [pa,port_eq (hf.conflict g.obstructed)] at same
    have hit := p.injective (same.symm.trans (Equiv.swap_apply_left i (f x)).symm)
    unfold q at hit
    split at hit
    · exact ij hit.symm
    contradiction
  refine ⟨Sum.elim f (p ∘ q),?_⟩
  rintro (a|a) (b|b) adj eq
  · obtain ⟨ab,ne⟩ := deleteEdges_adj.mp adj
    exact (ne (hf ab eq)).elim
  · exact (sep a b adj eq).elim
  · exact (sep b a adj eq.symm).elim
  have ab : a ≠ b := adj
  have hit : q a = q b := p.injective eq
  by_cases ai : a = i
  · have bi : b ≠ i := ai ▸ ab.symm
    simp only [q,if_pos ai,if_neg bi] at hit
    exact Sym2.eq_iff.mpr (Or.inl ⟨congrArg Sum.inr ai,congrArg Sum.inr hit.symm⟩)
  by_cases bi : b = i
  · simp only [q,if_neg ai,if_pos bi] at hit
    exact Sym2.eq_iff.mpr (Or.inr ⟨congrArg Sum.inr hit,congrArg Sum.inr bi⟩)
  simp only [q,if_neg ai,if_neg bi] at hit
  exact (ab hit).elim

theorem attach_critical (g : EdgeCritical G 5) (xy : G.Adj x y) :
    EdgeCritical (attach G x y) 5 := by
  obtain ⟨f,hf⟩ := attach_link g xy 0
  refine ⟨⟨Coloring.mk (liftColor (.inl (port x y 0)) f) (fun e => hf.lift e)⟩,attach_obstruction x y g.obstructed,?_⟩
  rintro (a|a) (b|b) adj
  all_goals apply colorable_delete_iff.mpr
  · exact attach_old g xy adj
  · change a = port x y b at adj
    subst a
    exact attach_link g xy b
  · change b = port x y a at adj
    subst b
    obtain ⟨c,hc⟩ := attach_link g xy a
    exact ⟨c,hc.flip⟩
  exact attach_clique g xy adj

theorem attach_live (x y : V) (lg : ∀ v, ∃ w, G.Adj v w) (z : V ⊕ Fin 5) :
    ∃ w, (attach G x y).Adj z w := by
  rcases z with v|i
  · by_cases vx : v = x
    · subst v
      exact ⟨.inr 1,rfl⟩
    by_cases vy : v = y
    · subst v
      exact ⟨.inr 0,rfl⟩
    obtain ⟨w,e⟩ := lg v
    refine ⟨.inl w,deleteEdges_adj.mpr ⟨e,?_⟩⟩
    intro eq
    rcases Sym2.eq_iff.mp eq with h|h
    · exact vx h.1
    exact vy h.1
  exact ⟨.inl (port x y i),rfl⟩

end Erdos917.Construction