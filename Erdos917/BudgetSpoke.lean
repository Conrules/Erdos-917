import Erdos917.BudgetCover

/-!
# Using the same second witness at every edge into a triangle neighborhood
-/

namespace Erdos917.Budget
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} {G F : SimpleGraph V} {a b c x y p q : V}
    {A B U W S T P Q : Finset V} {d r i j : ℕ} {f g : V → V}
    {D Y : Finset V}

theorem palette_cut {L : Finset (Fin 5)} {x y z : Fin 5} (small : L.card ≤ 2)
    (hx : x ∈ L) (hy : y ∈ L) (hz : z ∈ L) (ne : x ≠ y) :
    x = z ↔ y ≠ z := by
  constructor
  · rintro rfl h
    exact ne h.symm
  · intro yz
    exact same_alternative small hy hx hz ne.symm yz

/-- If every column vertex sees b, the anchor b itself can be used
as the second blocking vertex. No degree condition at b is needed. -/
theorem fixed_spoke (an : Anchors G a b c A D)
    (all : ∀ y ∈ D, G.Adj b y) (crit : EdgeCritical G 5)
    (hx : x ∈ A) (hy : y ∈ D) (xy : G.Adj x y) :
    ∃ p, ¬ G.Adj a p ∧ Bridge (traceGraph G A D p b) x y := by
  obtain ⟨w,hw⟩ := colorable_delete_iff.mp (crit.erase xy)
  have ok (t : V) (ht : t = a ∨ t = b ∨ t = c) : t ≠ x ∧ t ≠ y :=
    ⟨fun e => (an.outside t ht).1 (e.symm ▸ hx),
     fun e => (an.outside t ht).2 (e.symm ▸ hy)⟩
  have ha := ok a (.inl rfl)
  have hb := ok b (.inr (.inl rfl))
  have hc := ok c (.inr (.inr rfl))
  have xa : w x ≠ w a := by
    rw [hw.conflict crit.obstructed]
    exact (hw.validAt ha (an.cols _ hy).1).symm
  obtain ⟨p,xp,eq⟩ := hw.blocker crit.obstructed (w a)
  have pn : p ≠ x ∧ p ≠ y := by
    refine ⟨xp.ne.symm,?_⟩
    rintro rfl
    exact (hw.validAt ha (an.cols _ hy).1) eq.symm
  let L := univ \ ({w a,w b,w c} : Finset (Fin 5))
  have small : L.card ≤ 2 := by
    have key : ({w a,w b,w c} : Finset (Fin 5)).card = 3 :=
      card_triple_eq_three_iff.mpr
        ⟨hw.validAt ha an.ab,hw.validAt ha an.ac,hw.validAt hb an.bc⟩
    unfold L
    rw [card_sdiff_of_subset (subset_univ _),key,card_univ,Fintype.card_fin]
  have row (u) (hu : u ∈ A) (ua : w u ≠ w a) : w u ∈ L := by
    have ub := (hw.validAt hb (an.rows u hu).1).symm
    have uc := (hw.validAt hc (an.rows u hu).2).symm
    simp [L,ua,ub,uc]
  have col (v) (hv : v ∈ D) : w v ∈ L := by
    have va := (hw.validAt ha (an.cols v hv).1).symm
    have vb := (hw.validAt hb (all v hv)).symm
    have vc := (hw.validAt hc (an.cols v hv).2).symm
    simp [L,va,vb,vc]
  refine ⟨p,fun e => hw.validAt ha e eq.symm,⟨hx,xp.symm,hy,all _ hy,xy⟩,
    fun u => w u = w x,fun v => w v ≠ w x,rfl,
    fun ne => ne (hw.conflict crit.obstructed).symm,?_⟩
  rintro u v ⟨hu,pu,hv,_,uv⟩ ne
  have ua : w u ≠ w a := fun e => hw.validAt pn pu (eq.trans e.symm)
  have diff : w u ≠ w v := by
    intro e
    rcases Sym2.eq_iff.mp (hw uv e) with h|h
    · exact ne.elim (fun z => z h.1) (fun z => z h.2)
    · exact Set.disjoint_left.mp an.disjoint (h.1 ▸ hu) hy
  exact palette_cut small (row u hu ua) (col v hv) (row x hx xa) diff

end Erdos917.Budget
