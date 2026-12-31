import Erdos917.ProfileSplit

/-!
# External witnesses with their two degree bounds on the same bridge
-/

namespace Erdos917.Profile
open Finset
open scoped Classical

open SimpleGraph ColumnElim

variable {V : Type*} {G : SimpleGraph V} {A B C O : Finset V} {x y : V}
  {f : V → Fin 5} {r k : ℕ} {b : B} {a : A}
  {q θ β : ℝ} {i j : Fin 5}

/-- A certificate in which both witnesses are outside the core.
Both degree tests use the witnesses of the displayed cut. -/
def Priced (G : SimpleGraph V) (A B O : Finset V) (r : ℕ) (b : B) (a : A) : Prop :=
  ∃ u v : O, ∃ L Z,
    (near G A u.val).card + (near G A b.val).card ≤ A.card+r ∧
    (near G B v.val).card + (near G B a.val).card ≤ B.card+r ∧
    Cut (adjCols G A B) (adjCols G A O u) (adjCols G B O v) b a L Z

theorem View.blocked_degree (c : View G A B C r x y f)
    (D : Finset V) (z : V) (diff : i ≠ 4)
    (few : ((near G D z).filter fun v => f v.val ≠ i).card ≤ r)
    {u : V} (hu : f u = i) :
    (near G D u).card + (near G D z).card ≤ D.card+r := by
  by_contra! many
  rw [add_comm (near G D u).card,← Fintype.card_coe] at many
  obtain ⟨v,hv,_,ok⟩ := shared (R := fun v : D => f v.val ≠ i) few many
  exact c.no_other (by rw [c.conflict]; exact diff.symm) (near_iff.mp hv).symm
    (not_not.mp ok) hu

theorem View.column_loss (c : View G A B C r x y f)
    (oriented : ∀ v : B, f v.val ≠ 2) :
    ((near G B x).filter fun v => f v.val ≠ 1).card ≤ r := by
  refine le_trans (card_le_card ?_) c.second
  intro v hv
  obtain ⟨h,n⟩ := mem_filter.mp hv
  exact mem_filter.mpr ⟨h,n,oriented v⟩

theorem View.priced (c : View G A B C r a.val b.val f)
    (p : Parts G A B C O q β r) (crit : EdgeCritical G 5)
    (adj : G.Adj a.val b.val)
    (left : θ ≤ β) (right : θ ≤ 1-β) (vis : q*relative G A q b.val ≤ θ)
    (oriented : ∀ v : B, f v.val ≠ 2) :
    Priced G A B O r b a := by
  have s := p.layout (seen := bright G A B q θ) left right (fun _ hb => hb)
  have seen := c.avoids_zero s vis
  have cols (v : V) (hv : v ∈ (B : Set V)) : f v ≠ 0 ∧ f v ≠ 2 :=
    ⟨seen v (mem_union_left _ hv),oriented ⟨v,hv⟩⟩
  obtain ⟨u,v,hu,hv,edge,L,Z,yes,no,agree⟩ :=
    c.proper.bridge crit.obstructed adj (U := (A : Set V)) a.property
      (W := (B : Set V)) b.property (s.separate b)
      (a := 0) (b := 1) (c := 2) (by decide) (by decide) (by decide) c.row cols
  have du := c.blocked_degree A b.val (i := 0) (by decide) c.first hu
  have dv := c.blocked_degree B a.val (i := 1) (by decide) (c.column_loss oriented) hv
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
    · exact False.elim (p.middle v h b.val b.property vb)
    · exact False.elim (not_lt.mpr dv (by rw [add_comm (near G B v).card]; exact p.cross a v h))
    · exact h
  refine ⟨⟨u,outU⟩,⟨v,outV⟩,fun w => L w.val,fun w => Z w.val,du,dv,
    near_iff.mpr ua.symm,near_iff.mpr vb.symm,near_iff.mpr adj,yes,no,?_⟩
  intro l hl w hw e ne
  have lu : G.Adj l.val u := near_iff.mp hl
  have wv : G.Adj w.val v := near_iff.mp hw
  apply agree (u := l.val) (v := w.val)
    ⟨l.property,lu.symm,w.property,wv.symm,near_iff.mp e⟩
  exact ne.imp (fun bad eq => bad (Subtype.ext eq)) (fun bad eq => bad (Subtype.ext eq))

/-- A finite test depending on the particular row of the target. -/
theorem Parts.priced_local [Fintype V] (p : Parts G A B C O q β r)
    (crit : EdgeCritical G 5) (adj : G.Adj a.val b.val)
    (bound : 5*k+1 ≤ r) (ok : ¬ Exceptional G G.Adj k a.val b.val)
    (rev : ¬ Exceptional G G.Adj k b.val a.val)
    (left : θ ≤ β) (right : θ ≤ 1-β) (qθ : q ≤ θ)
    (vis : q*relative G A q b.val ≤ θ)
    (cost : vacancies G B C ≤ (A.card:ℝ)^2*q*θ + A.card*(β-θ)*slack G A B q a.val +
      A.card*(1-β-θ)*slack G A C q a.val) :
    Priced G A B O r b a := by
  obtain ⟨f,h⟩ := colorable_delete_iff.mp (crit.erase adj)
  obtain ⟨F,proper,hx,t,s⟩ := p.orient
    (regular_tints crit adj h ok bound)
    (regular_tints crit adj.symm h.flip rev bound) h (h.conflict crit.obstructed).symm
  have v := p.view crit proper hx t s
  exact v.priced p crit adj left right vis fun w hw =>
    (not_lt.mpr cost) (v.split_floor p t qθ w hw)

/-- When B is the larger of the two remaining parts, the global missing
pair hypothesis applies to every regular edge between A and B. -/
theorem Parts.priced_all [Fintype V] (p : Parts G A B C O q θ r)
    (crit : EdgeCritical G 5) (adj : G.Adj a.val b.val)
    (bound : 5*k+1 ≤ r) (ok : ¬ Exceptional G G.Adj k a.val b.val)
    (rev : ¬ Exceptional G G.Adj k b.val a.val)
    (half : θ ≤ 1-θ) (cost : vacancies G B C ≤ (A.card:ℝ)^2*q*θ) :
    Priced G A B O r b a := by
  refine p.priced_local crit adj bound ok rev le_rfl half p.le (p.all_first b) ?_
  have h := mul_nonneg (mul_nonneg p.pos.le (sub_nonneg.mpr half))
    ((Nat.cast_nonneg _).trans_lt (p.flip.slack_pos a)).le
  linarith only [cost,h]

end Erdos917.Profile
