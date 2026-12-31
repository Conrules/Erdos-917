import Erdos917.MissSingle

/-!
# Two neighbors in a singleton cell preclude a terminal label
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {v : Fin 4 → V}
    {x y z p q : V} {i j k l : Fin 4} {f : V → Fin 5} {g : Fin 4 → Fin 5}

noncomputable def cellContacts (G F : SimpleGraph V) (v : Fin 4 → V) (z : V) (i : Fin 4) :=
  (cell F v i).filter fun x => G.Adj z x

noncomputable def repeats (G F : SimpleGraph V) (v : Fin 4 → V) (z : V) :=
  (labels F v z).filter fun i => 2 ≤ (cellContacts G F v z i).card

theorem repeats_subset (G F : SimpleGraph V) (v : Fin 4 → V) (z : V) :
    repeats G F v z ⊆ labels F v z := filter_subset _ _

theorem FourFrame.stop_sparse (r : FourFrame G F v) (crit : EdgeCritical G 5)
    (pair : Coupled G F) (le : F ≤ G) (all : ∀ a, Center F v a)
    (h : j ∈ stopLabels G F v z k) : (cellContacts G F v z j).card ≤ 1 := by
  obtain ⟨x,t,u⟩ := mem_stopLabels.mp h
  have kj := (u.source t r crit pair all le).diff
  obtain ⟨f,off,eq⟩ := u.witness
  have sub : cellContacts G F v z j ⊆ {x} := by
    intro y hy
    obtain ⟨m,adj⟩ := mem_filter.mp hy
    apply mem_singleton.mpr
    by_contra ne
    have fixed := r.fixed pair.narrow le (all k) t.out t.seen off kj
      (fun _ b => cell_sees m b) ne
    exact off.validAt ⟨(cell_sees m kj).ne.symm,ne⟩ adj.symm (fixed.trans eq.symm)
  exact (card_le_card sub).trans (card_singleton _).le

theorem FourFrame.repeat_disjoint (r : FourFrame G F v) (crit : EdgeCritical G 5)
    (pair : Coupled G F) (le : F ≤ G) (all : ∀ a, Center F v a) (z : V) (k : Fin 4) :
    Disjoint (repeats G F v z) (stopLabels G F v z k) := by
  apply Finset.disjoint_left.mpr
  intro j hj m
  have two := (mem_filter.mp hj).2
  have one := r.stop_sparse crit pair le all m
  omega

theorem ListMap.no_repeat (m : ListMap G F v k l f g) (kl : k ≠ l)
    (hj : j ∈ repeats G F v z) : f z ≠ g j := by
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (cellContacts G F v z j).card from
    lt_of_lt_of_le (by decide) (mem_filter.mp hj).2)
  obtain ⟨cell,adj⟩ := mem_filter.mp hx
  intro same
  exact m.proper x (mem_cell.mp cell).1 z adj.symm ((m.cell_fixed kl cell).trans same.symm)

theorem repeat_barred (hj : j ∈ repeats G F v z) : Barred G F v z j := by
  obtain ⟨a,aj,_,_⟩ := other_center j j j
  exact ⟨a,j,aj.symm,aj.symm,fun _ _ kl _ _ _ m => m.no_repeat kl hj⟩


end Erdos917
