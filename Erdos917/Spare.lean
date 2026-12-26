import Erdos917.LockStable

/-!
# A second private-neighbor count

When the deleted target is locked to color j, a blocker in that
color cannot see the original cell of j. If it has only two labels,
it cannot serve either cell, since the other label would lock it to j.
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {v : Fin 4 → V}
    {i j k : Fin 4} {p q : V}

noncomputable def spare (G F : SimpleGraph V) (v : Fin 4 → V) (q : V) :=
  (labels F v q \ serves G F v q).filter fun _ =>
    2 ≤ (labels F v q).card ∧ ((labels F v q).card = 2 → serves G F v q = ∅)

theorem FourFrame.spare_mem (r : FourFrame G F v)
    (crit : EdgeCritical G 5) (nar : Narrow G F) (le : F ≤ G)
    (all : ∀ k, Center F v k) (hp : Locked G F v j p) (edge : G.Adj p q)
    (miss : j ∈ labels F v q) (free : j ∉ serves G F v q) : j ∈ spare G F v q := by
  refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨miss,free⟩,?_,?_⟩
  · have pos := card_pos.mpr ⟨j,miss⟩
    by_contra! small
    obtain ⟨i,eq⟩ := card_eq_one.mp (show (labels F v q).card = 1 by omega)
    rw [eq] at miss
    exact r.lock_single crit nar le all hp (eq.trans (by rw [mem_singleton.mp miss])) edge
  intro two
  apply eq_empty_iff_forall_notMem.mpr
  intro i si
  have ij : i ≠ j := fun e => free (e ▸ si)
  have eq := other_label (serves_subset _ _ _ _ si) miss ij two
  exact r.lock_stable crit nar le all hp ⟨i,ij,eq,si⟩ edge

/-- Private among all the locked targets visible from k. -/
theorem FourFrame.next_private (r : FourFrame G F v) (crit : EdgeCritical G 5)
    (nar : Narrow G F) (le : F ≤ G) (all : ∀ k, Center F v k)
    (hp : Locked G F v j p) (ep : F.Adj (v k) p) :
    ∃ q, j ∈ spare G F v q ∧ G.Adj p q ∧
      ∀ w, Locked G F v j w → F.Adj (v k) w → G.Adj w q → w = p := by
  have out := hp.out all
  have kj : k ≠ j := fun e => mem_labels.mp hp.miss (e ▸ ep)
  obtain ⟨f,hf⟩ := colorable_delete_iff.mp (crit.erase (le ep))
  obtain ⟨q,edge,eq⟩ := hf.flip.blocker crit.obstructed (f (v j))
  have ok : v j ≠ v k ∧ v j ≠ p :=
    ⟨fun e => kj (r.inj e.symm),fun e => out ⟨j,e⟩⟩
  have miss : j ∈ labels F v q := mem_labels.mpr fun e => hf.validAt ok (le e) eq.symm
  have free : j ∉ serves G F v q := by
    intro serv
    obtain ⟨_,_,x,hx,xq⟩ := mem_filter.mp serv
    have xp := (hp.apart hx).symm
    have same := r.fixed nar le (all k) out ep hf kj (fun _ h => cell_sees hx h) xp
    exact hf.validAt ⟨(cell_sees hx kj).ne.symm,xp⟩ xq (same.trans eq.symm)
  refine ⟨q,r.spare_mem crit nar le all hp edge miss free,edge,?_⟩
  intro w hw ew wq
  by_contra ne
  have same := r.lock_other nar le (all k) out hp.two ep hf hw ew ne
  exact hf.validAt ⟨ew.ne.symm,ne⟩ wq (same.trans eq.symm)

end Erdos917
