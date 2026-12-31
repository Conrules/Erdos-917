import Erdos917.BudgetOdd

/-!
# Missing vertices forced by pairwise nonbipartite intersections
-/

namespace Erdos917.Budget
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} {G F : SimpleGraph V} {a b c x y p q : V}
    {A B U W S T P Q : Finset V} {d r i j : ℕ} {f g : V → V}
    {K L R X Y C : Finset V} {n k t : ℕ}
    {z : V} {w : V → Fin 5} {O : Set V}

theorem JointOdd.private_contact (h : JointOdd G a y C) (crit : EdgeCritical G 5)
    (hx : x ∈ C) :
    ∃ p, ¬G.Adj a p ∧ G.Adj x p ∧ ∀ z ∈ C, G.Adj z p → z = x := by
  obtain ⟨w,col⟩ := colorable_delete_iff.mp (crit.erase (h.hit _ hx))
  obtain ⟨p,xp,pa⟩ := col.blocker crit.obstructed (w a)
  refine ⟨p,fun e => col.validAt (h.away hx) e pa.symm,xp,?_⟩
  intro z hz zp
  by_contra ne
  have eq := h.forced crit.obstructed hx hz ne col
  exact col.validAt ⟨ne,(h.hit z hz).ne⟩ zp (eq.trans pa.symm)

theorem JointOdd.stable (h : JointOdd G a y C) (crit : EdgeCritical G 5)
    (size : 3 ≤ C.card) (hx : x ∈ C) (hz : z ∈ C) : ¬G.Adj x z := by
  have ex : ¬C ⊆ ({x,z} : Finset V) := by
    intro sub
    have le := (card_le_card sub).trans card_le_two
    omega
  obtain ⟨u,hu,out⟩ := not_subset.mp ex
  simp only [mem_insert,mem_singleton,not_or] at out
  obtain ⟨w,col⟩ := colorable_delete_iff.mp (crit.erase (h.hit _ hu))
  have e1 := h.forced crit.obstructed hu hx (Ne.symm out.1) col
  have e2 := h.forced crit.obstructed hu hz (Ne.symm out.2) col
  exact fun e => col.validAt ⟨(Ne.symm out.1),(h.hit x hx).ne⟩ e (e1.trans e2.symm)

theorem JointOdd.bound (h : JointOdd G a y C) (crit : EdgeCritical G 5)
    (l : CoverSupply G a A U S P d r i) (k : CoverMatch G A U f)
    (hd : 0 < d) (half : d ≤ 2*r) (sub : C ⊆ A)
    (ind : ∀ x ∈ C, ∀ z ∈ C, ¬G.Adj x z) :
    i ≤ (A \ C).card := by
  by_contra! few
  have priv (x) (hx : x ∈ C) (xs : x ∈ S) :
      ∃ p ∈ P, G.Adj x p ∧ ∀ z ∈ C, G.Adj z p → z = x := by
    obtain ⟨p,ap,xp,only⟩ := h.private_contact crit hx
    exact ⟨p,l.small ap xs xp (leaves_low hd half few only),xp,only⟩
  exact (not_lt_of_ge (l.gather k sub ind priv)) few

theorem JointOdd.large [Fintype V] (h : JointOdd G a y C) (crit : EdgeCritical G 5)
    (l : Admissible G a A U d r i) (k : CoverMatch G A U f)
    (miss : ∀ z ∈ A, ¬G.Adj a z)
    (hd : 0 < d) (half : d ≤ 2*r) (sub : C ⊆ A) (size : 3 ≤ C.card) :
    C.card + i ≤ A.card := by
  obtain ⟨_,_,z⟩ := l.supply k.stable miss
  have low := h.bound crit z k hd half sub (fun _ hx _ hp => h.stable crit size hx hp)
  have card := card_sdiff_add_card_eq_card sub
  omega

end Erdos917.Budget
