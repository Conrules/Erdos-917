import Erdos917.FourColors
import Erdos917.Lock

/-!
# List colorings from the six anchor deletions

Every non-anchor adjacent to at least one end of the deleted
anchor edge receives one of its missing labels. In particular all
single-label cells and all visible locked vertices have fixed colors.
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {v : Fin 4 → V}
    {i j k l : Fin 4} {x p q : V} {f : V → Fin 5} {g : Fin 4 → Fin 5}

def InView (F : SimpleGraph V) (v : Fin 4 → V) (k l : Fin 4) (x : V) : Prop :=
  F.Adj (v k) x ∨ F.Adj (v l) x

structure ListMap (G F : SimpleGraph V) (v : Fin 4 → V) (k l : Fin 4)
    (f : V → Fin 5) (g : Fin 4 → Fin 5) : Prop where
  proper : ∀ x, x ∉ Set.range v → ∀ y, G.Adj x y → f x ≠ f y
  list : ∀ x, x ∉ Set.range v → InView F v k l x →
    ∃ i ∈ labels F v x, f x = g i

omit [Fintype V] in
theorem FourFrame.list_map (r : FourFrame G F v) (crit : EdgeCritical G 5)
    (pair : Coupled G F) (le : F ≤ G) (hk : Center F v k) (hl : Center F v l)
    (ne : k ≠ l) : ∃ f g, ListMap G F v k l f g := by
  obtain ⟨f,h⟩ := colorable_delete_iff.mp (crit.erase (r.clique _ _ ne))
  obtain ⟨g,rep⟩ := r.representatives crit pair hk hl ne h
  have ok (u : V) (out : u ∉ Set.range v) (p : V) (up : G.Adj u p) : f u ≠ f p :=
    h.validAt ⟨fun e => out ⟨k,e.symm⟩,fun e => out ⟨l,e.symm⟩⟩ up
  refine ⟨f,g,ok,?_⟩
  intro u out view
  have off : f u ≠ f (v k) := by
    rcases view with e | e
    · exact ok _ out _ (le e.symm)
    rw [h.conflict crit.obstructed]
    exact ok _ out _ (le e.symm)
  obtain ⟨a,eq⟩ := rep.all _ off
  refine ⟨a,mem_labels.mpr (fun e => ?_),eq.symm⟩
  by_cases ak : a = k
  · subst a
    exact rep.left.2 _ e (fun z => out ⟨l,z.symm⟩) eq.symm
  by_cases al : a = l
  · subst a
    exact rep.right.2 _ e (fun z => out ⟨k,z.symm⟩) eq.symm
  exact ok _ out _ (le e.symm) (eq.symm.trans (rep.other _ ak al))

theorem cell_in_view (hx : x ∈ cell F v i) (ne : k ≠ l) : InView F v k l x := by
  by_cases ki : k = i
  · subst i
    exact Or.inr (cell_sees hx ne.symm)
  exact Or.inl (cell_sees hx ki)

theorem ListMap.cell_fixed (h : ListMap G F v k l f g) (ne : k ≠ l)
    (hx : x ∈ cell F v i) : f x = g i := by
  obtain ⟨a,ha,eq⟩ := h.list x (mem_cell.mp hx).1 (cell_in_view hx ne)
  rw [(mem_cell.mp hx).2] at ha
  exact (mem_singleton.mp ha) ▸ eq

theorem ListMap.free_color (h : ListMap G F v k l f g) (ne : k ≠ l)
    (col : f p = g i) : i ∉ serves G F v p := by
  intro mem
  obtain ⟨_,_,x,hx,xp⟩ := mem_filter.mp mem
  exact h.proper _ (mem_cell.mp hx).1 _ xp ((h.cell_fixed ne hx).trans col.symm)

theorem ListMap.lock_fixed (h : ListMap G F v k l f g) (ne : k ≠ l)
    (all : ∀ a, Center F v a) (hp : Locked G F v j p) (vis : InView F v k l p) :
    f p = g j := by
  obtain ⟨i,hi,eq⟩ := h.list p (hp.out all) vis
  obtain ⟨a,_,two,used⟩ := hp
  rw [two,mem_insert,mem_singleton] at hi
  rcases hi with e | e
  · subst i
    exact (h.free_color ne eq used).elim
  exact e ▸ eq

theorem Locked.in_view (hp : Locked G F v j p) (ne : k ≠ l)
    (jk : j ≠ k) (jl : j ≠ l) : InView F v k l p := by
  by_contra no
  unfold InView at no
  push Not at no
  have hk := mem_labels.mpr no.1
  have hl := mem_labels.mpr no.2
  have mem := hp.miss
  rw [other_label hk hl ne hp.two] at mem
  simp [jk,jl] at mem

end Erdos917
