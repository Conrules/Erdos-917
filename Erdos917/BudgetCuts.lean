import Erdos917.BudgetGuard

/-!
# Restricting deletion cuts to a pair of smaller shores
-/

namespace Erdos917.Budget
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} {G F : SimpleGraph V} {a b c x y p q : V}
    {A B S T P Q : Finset V} {d r i j : ℕ}

/-- Every cross edge has a pair of blocking vertices missing the
respective anchors. The cut is taken on the entire two shores. -/
def Cuts (G : SimpleGraph V) (a b : V) (A B : Finset V) : Prop :=
  ∀ x ∈ A, ∀ y ∈ B, G.Adj x y →
    ∃ p q, ¬G.Adj a p ∧ ¬G.Adj b q ∧ Bridge (traceGraph G A B p q) x y

theorem of_anchors (h : Anchors G a b c A B) (crit : EdgeCritical G 5) :
    Cuts G a b A B := by
  intro x hx y hy xy
  obtain ⟨f,hf⟩ := colorable_delete_iff.mp (crit.erase xy)
  have ok (t : V) (ht : t = a ∨ t = b ∨ t = c) : t ≠ x ∧ t ≠ y :=
    ⟨fun e => (h.outside t ht).1 (e.symm ▸ hx),
     fun e => (h.outside t ht).2 (e.symm ▸ hy)⟩
  have ha := ok a (.inl rfl)
  have hb := ok b (.inr (.inl rfl))
  have hc := ok c (.inr (.inr rfl))
  have hyA : y ∉ A := fun e => Set.disjoint_left.mp h.disjoint e hy
  obtain ⟨p,q,hp,hq,br⟩ := hf.bridge (U := A) (W := B) crit.obstructed xy hx hy hyA
    (hf.validAt ha h.ab) (hf.validAt ha h.ac) (hf.validAt hb h.bc)
    (fun u hu => ⟨(hf.validAt hb (h.rows u hu).1).symm,
      (hf.validAt hc (h.rows u hu).2).symm⟩)
    (fun v hv => ⟨(hf.validAt ha (h.cols v hv).1).symm,
      (hf.validAt hc (h.cols v hv).2).symm⟩)
  exact ⟨p,q,fun e => hf.validAt ha e hp.symm,fun e => hf.validAt hb e hq.symm,br⟩

theorem Cuts.sub (h : Cuts G a b A B) (left : S ⊆ A) (right : T ⊆ B) :
    Cuts G a b S T := by
  intro x hx y hy e
  obtain ⟨p,q,hp,hq,⟨_,px,_,qy,xy⟩,L,R,l,r,cut⟩ := h x (left hx) y (right hy) e
  refine ⟨p,q,hp,hq,⟨hx,px,hy,qy,xy⟩,L,R,l,r,?_⟩
  rintro u v ⟨hu,pu,hv,qv,uv⟩ ne
  exact cut ⟨left hu,pu,right hv,qv,uv⟩ ne

theorem guard_of_bridge (h : Bridge (traceGraph G A B p q) x y) :
    Guard G A B p q x y := by
  intro u hu pu ux v hv qv vy uy xv uv
  have m := h.1
  exact h.noRectangle ux vy ⟨m.1,m.2.1,hv,qv.symm,xv⟩
    ⟨hu,pu.symm,hv,qv.symm,uv⟩ ⟨hu,pu.symm,m.2.2.1,m.2.2.2.1,uy⟩

def views (G : SimpleGraph V) (S P : Finset V) (p : P) : Set (↑S : Set V) :=
  {u | G.Adj u.val p.val}

theorem restrict_bridge {x : (↑S : Set V)} {y : (↑T : Set V)}
    (left : S ⊆ A) (right : T ⊆ B) (hp : p ∈ P) (hq : q ∈ Q)
    (br : Bridge (traceGraph G A B p q) x.val y.val) :
    Certified (across G S T) (views G S P) (views G T Q) x y := by
  obtain ⟨⟨_,px,_,qy,xy⟩,L,R,l,r,cut⟩ := br
  refine ⟨⟨p,hp⟩,⟨q,hq⟩,⟨px.symm,qy.symm,xy⟩,fun u => L u.val,
    fun v => R v.val,l,r,?_⟩
  rintro u v ⟨up,vq,uv⟩ ne
  have pu : G.Adj u.val p := up
  have qv : G.Adj v.val q := vq
  apply cut ⟨left u.property,pu.symm,right v.property,qv.symm,uv⟩
  exact ne.imp (fun m e => m (Subtype.ext e)) (fun m e => m (Subtype.ext e))

end Erdos917.Budget
