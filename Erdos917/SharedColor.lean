import Erdos917.Contact
import Erdos917.FourColors

/-!
# One color shared by two sets of exterior witnesses

Use a single coloring after deleting ab. A reached vertex opposite
b has the color omitted at b and a reached vertex opposite a has
the color omitted at a. The corresponding exterior witnesses that
see the other anchor and the common neighborhood must take the
color of c, as must the reached vertices opposite c.
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {a b c w p : V}

theorem AnchorTriple.shared_color (t : AnchorTriple F a b c) (crit : EdgeCritical G 5)
    (pair : Coupled G F) (le : F ≤ G) (hw : w ∈ common3 F a b c) :
    ∃ f : V → Fin 5, ProperOff G a b f ∧
      (∀ x ∈ reached G F c a b, f x = f c) ∧
      (∀ p ∈ contact G (common3 F a b c), F.Adj a p → p ≠ b →
        p ∈ contact G (reached G F b c a) → f p = f c) ∧
      (∀ p ∈ contact G (common3 F a b c), F.Adj b p → p ≠ a →
        p ∈ contact G (reached G F a b c) → f p = f c) := by
  obtain ⟨aw,bw,cw⟩ := mem_common3.mp hw
  have cl := fourAt_clique t aw bw cw
  have h (k) : Center F (fourAt a b c w) k := cl k
  have r := frame_of_two (fun i j e => le (cl i j e)) (h 0) (h 1) (by decide)
  obtain ⟨f,hf⟩ := colorable_delete_iff.mp (crit.erase (le t.ab))
  obtain ⟨g,rep⟩ := r.representatives crit pair (h 0) (h 1) (by decide) hf
  have col : g 2 = f c := rep.other 2 (by decide) (by decide)
  have initial (v) (va : v ≠ a) (vb : v ≠ b) (view : F.Adj a v ∨ F.Adj b v) :
      f v = g 0 ∨ f v = g 1 ∨ f v = f c ∨ f v = g 3 := by
    have off : f v ≠ f a := by
      rcases view with av | bv
      · exact hf.validAt ⟨va,vb⟩ (le av.symm)
      rw [hf.conflict crit.obstructed]
      exact hf.validAt ⟨va,vb⟩ (le bv.symm)
    obtain ⟨i,eq⟩ := rep.all (f v) off
    fin_cases i
    · exact Or.inl eq.symm
    · exact Or.inr (.inl eq.symm)
    · exact Or.inr (.inr (.inl (eq.symm.trans col)))
    · exact Or.inr (.inr (.inr eq.symm))
  have single (v : V) (hv : v ∈ common3 F a b c) : f v = g 3 := by
    obtain ⟨av,bv,cv⟩ := mem_common3.mp hv
    rcases initial _ av.ne.symm bv.ne.symm (.inl av) with eq | eq | eq | eq
    · exact (rep.left.2 _ av bv.ne.symm eq).elim
    · exact (rep.right.2 _ bv av.ne.symm eq).elim
    · exact (hf.validAt ⟨av.ne.symm,bv.ne.symm⟩ (le cv.symm) eq).elim
    exact eq
  have three (v) (va : v ≠ a) (vb : v ≠ b) (view : F.Adj a v ∨ F.Adj b v)
      (meet : v ∈ contact G (common3 F a b c)) : f v = g 0 ∨ f v = g 1 ∨ f v = f c := by
    obtain ⟨u,hu,vu⟩ := mem_contact.mp meet
    rcases initial _ va vb view with eq | eq | eq | eq
    · exact Or.inl eq
    · exact Or.inr (.inl eq)
    · exact Or.inr (.inr eq)
    exact (hf.validAt ⟨va,vb⟩ vu (eq.trans (single u hu).symm)).elim
  refine ⟨f,hf,?_,?_,?_⟩
  · intro x hx
    obtain ⟨hs,hc⟩ := mem_inter.mp hx
    obtain ⟨_,_,ax,bx⟩ := (mem_shore F).mp hs
    rw [common3_rotate F b c a,common3_rotate F a b c] at hc
    rcases three _ ax.ne.symm bx.ne.symm (.inl ax) hc with e | e | e
    · exact (rep.left.2 _ ax bx.ne.symm e).elim
    · exact (rep.right.2 _ bx ax.ne.symm e).elim
    exact e
  · intro p hp ap pb meet
    obtain ⟨x,hx,px⟩ := mem_contact.mp meet
    obtain ⟨hs,hc⟩ := mem_inter.mp hx
    obtain ⟨xb,_,cx,ax⟩ := (mem_shore F).mp hs
    rw [common3_rotate F a b c] at hc
    have fx : f x = g 1 := by
      rcases three _ ax.ne.symm xb (.inl ax) hc with e | e | e
      · exact (rep.left.2 _ ax xb e).elim
      · exact e
      exact (hf.validAt ⟨ax.ne.symm,xb⟩ (le cx.symm) e).elim
    rcases three _ ap.ne.symm pb (.inl ap) hp with e | e | e
    · exact (rep.left.2 _ ap pb e).elim
    · exact (hf.validAt ⟨ap.ne.symm,pb⟩ px (e.trans fx.symm)).elim
    exact e
  intro p hp bp pa meet
  obtain ⟨x,hx,px⟩ := mem_contact.mp meet
  obtain ⟨hs,hc⟩ := mem_inter.mp hx
  obtain ⟨xa,_,bx,cx⟩ := (mem_shore F).mp hs
  have fx : f x = g 0 := by
    rcases three _ xa bx.ne.symm (.inr bx) hc with e | e | e
    · exact e
    · exact (rep.right.2 _ bx xa e).elim
    exact (hf.validAt ⟨xa,bx.ne.symm⟩ (le cx.symm) e).elim
  rcases three _ pa bp.ne.symm (.inr bp) hp with e | e | e
  · exact (hf.validAt ⟨pa,bp.ne.symm⟩ px (e.trans fx.symm)).elim
  · exact (rep.right.2 _ bp pa e).elim
  exact e

end Erdos917
