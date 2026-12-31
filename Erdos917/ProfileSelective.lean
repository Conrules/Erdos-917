import Erdos917.ProfileCommon
import Erdos917.ProfileSubrect

/-!
# Using a column subset while controlling both full degrees
-/

namespace Erdos917.Profile
open Finset
open scoped Classical

open SimpleGraph ColumnElim

variable {V : Type*} {G : SimpleGraph V} {A B C O W : Finset V} {x y : V}
  {f : V → Fin 5} {r k d : ℕ} {b : W} {a : A}
  {q θ β : ℝ} {i j : Fin 5}

/-- Columns with at most r common neighbors with y in the third part. -/
noncomputable def unlinked (G : SimpleGraph V) (B C : Finset V) (r : ℕ) (y : V) :=
  univ.filter fun v : B => ¬Linked G C r y v.val

theorem View.linked_loss (c : View G A B C r x y f)
    (bad : (unlinked G B C r y).card ≤ d) :
    ((near G B x).filter fun v => f v.val ≠ 1).card ≤ r+d := by
  let T := (near G B x).filter fun v => f v.val ≠ 1 ∧ f v.val ≠ 2
  have sub : ((near G B x).filter fun v => f v.val ≠ 1) ⊆ T ∪ unlinked G B C r y := by
    intro v hv
    obtain ⟨e,h⟩ := mem_filter.mp hv
    by_cases l : Linked G C r y v.val
    · exact mem_union_left _ (mem_filter.mpr ⟨e,h,c.avoids_linked l⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,l⟩)
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add c.second bad))

theorem View.linked_block (c : View G A B C r x y f)
    (bad : (unlinked G B C r y).card ≤ d) {v : V} (hv : f v = 1) :
    (near G B v).card + (near G B x).card ≤ B.card+(r+d) := by
  by_contra! many
  rw [add_comm (near G B v).card,← Fintype.card_coe] at many
  obtain ⟨z,hz,_,ok⟩ :=
    shared (R := fun z : B => f z.val ≠ 1) (c.linked_loss bad) many
  exact c.no_other (by rw [c.conflict]; decide) (near_iff.mp hz).symm (not_not.mp ok) hv

theorem View.selective (c : View G A B C r a.val b.val f)
    (p : Parts G A B C O q β r) (crit : EdgeCritical G 5)
    (adj : G.Adj a.val b.val)
    (left : θ ≤ β) (right : θ ≤ 1-β) (vis : q*relative G A q b.val ≤ θ)
    (sub : W ⊆ B) (link : ∀ w : W, Linked G C r b.val w.val)
    (bad : (unlinked G B C r b.val).card ≤ d)
    (room : ∀ v ∈ C, B.card + (r+d) < (near G B a.val).card + (near G B v).card) :
    Subrect G A B A W O r (r+d) b a := by
  let b' : B := ⟨b.val,sub b.property⟩
  have s := p.layout (seen := bright G A B q θ) left right (fun _ hb => hb)
  have seen := c.avoids_zero (b := b') s vis
  have cols (v : V) (hv : v ∈ (W : Set V)) : f v ≠ 0 ∧ f v ≠ 2 :=
    ⟨seen v (mem_union_left _ (sub hv)),c.avoids_linked (link ⟨v,hv⟩)⟩
  obtain ⟨u,v,hu,hv,edge,L,Z,yes,no,agree⟩ :=
    c.proper.bridge crit.obstructed adj (U := (A : Set V)) a.property
      (W := (W : Set V)) b.property (s.separate b')
      (a := 0) (b := 1) (c := 2) (by decide) (by decide) (by decide) c.row cols
  have du := c.blocked_degree A b.val (i := 0) (by decide) c.first hu
  have dv := c.linked_block bad hv
  obtain ⟨_,ua,_,vb,_⟩ := edge
  have outU : u ∈ O := by
    rcases p.cover u with h|h|h|h
    · exact False.elim (p.left u h a.val a.property ua)
    · exact False.elim (seen u (mem_union_left _ h) hu)
    · exact False.elim (seen u (mem_union_right _ h) hu)
    · exact h
  have outV : v ∈ O := by
    rcases p.cover v with h|h|h|h
    · exact False.elim ((c.row v h).1 hv)
    · exact False.elim (p.middle v h b.val (sub b.property) vb)
    · exact False.elim (not_lt.mpr dv (by rw [add_comm (near G B v).card]; exact room v h))
    · exact h
  refine ⟨⟨u,outU⟩,⟨v,outV⟩,fun w => L w.val,fun w => Z w.val,du,dv,
    near_iff.mpr ua.symm,near_iff.mpr vb.symm,near_iff.mpr adj,yes,no,?_⟩
  intro l hl w hw e ne
  have lu : G.Adj l.val u := near_iff.mp hl
  have wv : G.Adj w.val v := near_iff.mp hw
  apply agree (u := l.val) (v := w.val)
    ⟨l.property,lu.symm,w.property,wv.symm,near_iff.mp e⟩
  exact ne.imp (fun bad eq => bad (Subtype.ext eq)) (fun bad eq => bad (Subtype.ext eq))

theorem Parts.selective [Fintype V] (p : Parts G A B C O q β r)
    (crit : EdgeCritical G 5) (bound : 5*k+1 ≤ r) (ha : a ∈ retain G A W k b)
    (left : θ ≤ β) (right : θ ≤ 1-β) (vis : q*relative G A q b.val ≤ θ)
    (sub : W ⊆ B) (link : ∀ w : W, Linked G C r b.val w.val)
    (bad : (unlinked G B C r b.val).card ≤ d)
    (room : (B.card:ℝ) + d ≤ A.card*q + (near G B a.val).card) :
    Subrect G A B A W O r (r+d) b a := by
  obtain ⟨e,ok,rev⟩ := mem_filter.mp ha
  have adj : G.Adj a.val b.val := near_iff.mp e
  let b' : B := ⟨b.val,sub b.property⟩
  obtain ⟨f,h⟩ := colorable_delete_iff.mp (crit.erase adj)
  obtain ⟨F,proper,hx,t,s⟩ := p.orient (b := b') (a := a)
    (regular_tints crit adj h ok bound)
    (regular_tints crit adj.symm h.flip rev bound) h (h.conflict crit.obstructed).symm
  have c := p.view crit proper hx t s
  refine c.selective (b := b) p crit adj left right vis sub link bad ?_
  intro v hv
  have deg := p.centers ⟨v,hv⟩
  change A.card*(1+q)+r < ((near G A v).card:ℝ)+(near G B v).card at deg
  have j : (B.card:ℝ) + (r + (d:ℝ)) < ((near G B a.val).card:ℝ) + (near G B v).card := by
    linarith only [room,deg,near_upper G A v]
  exact_mod_cast j

end Erdos917.Profile
