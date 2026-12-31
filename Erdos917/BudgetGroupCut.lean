import Erdos917.BudgetChoice

/-!
# A bridge through a designated vertex of a nonbipartite set
-/

namespace Erdos917.Budget
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} {G F : SimpleGraph V} {a b c x y p q : V}
    {A B U W S T P Q : Finset V} {d r i j : ℕ} {f g : V → V}
    {D Y : Finset V}
    {H : SimpleGraph V} {L R : V → V} {z : V}
    {J : V → Finset V} {w : V → Fin 5}

theorem Groups.columns (h : Groups G a b c A D J) (crit : EdgeCritical G 5) :
    ColumnCuts (restricted G A D J) a a A D := by
  have hit (z) (m : z ∈ D) := (h.center z).mpr (h.ay z m)
  refine ⟨hit,?_⟩
  intro x hx y hy edge
  obtain ⟨w,col⟩ := colorable_delete_iff.mp (crit.erase edge.1)
  obtain ⟨t,ty,sel⟩ := h.select crit hx hy col
  have eq := col.conflict crit.obstructed
  have xa : w x ≠ w a := by
    rw [eq]
    exact (col.validAt (h.valid hx hy).1 (h.ay _ hy)).symm
  obtain ⟨p,xp,pa⟩ := col.blocker crit.obstructed (w a)
  have no : ¬G.Adj a p := fun e => col.validAt (h.valid hx hy).1 e pa.symm
  have pn : p ≠ x ∧ p ≠ y :=
    ⟨xp.ne.symm,fun e => xa (eq.trans (e ▸ pa))⟩
  refine ⟨p,fun e => no e.1,⟨hx,((h.row hx no).mpr xp).symm,hy,hit _ hy,edge⟩,
    fun u => w u = w x,fun v => w (t v) ≠ w x,rfl,?_,?_⟩
  · change ¬ w (t y) ≠ w x
    rw [ty,eq]
    exact fun bad => bad rfl
  rintro u v ⟨hu,pu,hv,_,uv⟩ ne
  have ua : w u ≠ w a := fun e => col.validAt pn pu.1 (pa.trans e.symm)
  have diff : w u ≠ w (t v) := by
    intro same
    have adj := (sel v hv).2.2 u hu uv
    rcases Sym2.eq_iff.mp (col adj same) with e|e
    · exact ne.elim (fun k => k e.1) (fun k => k ((sel v hv).2.1 e.2))
    · exact h.notin hu (e.1.symm ▸ hy)
  exact palette_cut (h.palette hx hy col) (h.allowed hx hy col hu ua)
    (sel _ hv).1 (h.allowed hx hy col hx xa) diff

theorem Groups.deficit [Fintype V] (h : Groups G a b c A D J)
    (crit : EdgeCritical G 5) (l : Admissible G a A U 1 1 i) (k : CoverMatch G A U f)
    (quiet : ∀ y ∈ D, ¬SeesEdge (restricted G A D J) A y) :
    (∑ y ∈ D, (i - lackIn (restricted G A D J) A y)) ≤ i - (A \ U).card := by
  obtain ⟨_,_,s⟩ := l.supply k.stable h.miss
  exact (h.supply k s).column_sum (h.columns crit) (h.matching k) quiet

end Erdos917.Budget
