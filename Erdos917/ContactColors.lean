import Erdos917.Contact
import Erdos917.FourColors

/-!
# A common two-color restriction

At a fixed triangle, a retained neighbor of a that sees a common
neighbor in the original graph is restricted to two colors after
deleting ab. The two other reached shores have opposite colors.
Thus a vertex of this type cannot serve both shores.
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {a b c p : V}

theorem AnchorTriple.no_double (t : AnchorTriple F a b c) (crit : EdgeCritical G 5)
    (pair : Coupled G F) (le : F ≤ G) (ap : F.Adj a p) (pb : p ≠ b)
    (hit : p ∈ contact G (common3 F a b c))
    (left : p ∈ contact G (reached G F b c a))
    (right : p ∈ contact G (reached G F c a b)) : False := by
  obtain ⟨w,hw,_⟩ := mem_contact.mp hit
  obtain ⟨aw,bw,cw⟩ := mem_common3.mp hw
  have cl := fourAt_clique t aw bw cw
  have h (k) : Center F (fourAt a b c w) k := cl k
  have r := frame_of_two (fun i j e => le (cl i j e)) (h 0) (h 1) (by decide)
  obtain ⟨f,hf⟩ := colorable_delete_iff.mp (crit.erase (le t.ab))
  obtain ⟨g,rep⟩ := r.representatives crit pair (h 0) (h 1) (by decide) hf
  have col : g 2 = f c := rep.other 2 (by decide) (by decide)
  have choices (v : V) (av : F.Adj a v) (vb : v ≠ b) :
      f v = g 1 ∨ f v = g 2 ∨ f v = g 3 := by
    obtain ⟨i,eq⟩ := rep.all (f v) (hf.validAt ⟨av.ne.symm,vb⟩ (le av.symm))
    fin_cases i
    · exact (rep.left.2 _ av vb eq.symm).elim
    · exact Or.inl eq.symm
    · exact Or.inr (.inl eq.symm)
    · exact Or.inr (.inr eq.symm)
  have single (v : V) (hv : v ∈ common3 F a b c) : f v = g 3 := by
    obtain ⟨av,bv,cv⟩ := mem_common3.mp hv
    rcases choices _ av bv.ne.symm with eq | eq | eq
    · exact (rep.right.2 _ bv av.ne.symm eq).elim
    · exact (hf.validAt ⟨av.ne.symm,bv.ne.symm⟩ (le cv.symm) (eq.trans col)).elim
    exact eq
  have two (v : V) (av : F.Adj a v) (vb : v ≠ b)
      (meet : v ∈ contact G (common3 F a b c)) : f v = g 1 ∨ f v = g 2 := by
    obtain ⟨u,hu,vu⟩ := mem_contact.mp meet
    rcases choices v av vb with eq | eq | eq
    · exact Or.inl eq
    · exact Or.inr eq
    exact (hf.validAt ⟨av.ne.symm,vb⟩ vu (eq.trans (single u hu).symm)).elim
  rcases two p ap pb hit with hp | hp
  · obtain ⟨x,hx,px⟩ := mem_contact.mp left
    obtain ⟨hs,hc⟩ := mem_inter.mp hx
    obtain ⟨xb,_,cx,ax⟩ := (mem_shore F).mp hs
    rw [common3_rotate F a b c] at hc
    rcases two x ax xb hc with eq | eq
    · exact hf.validAt ⟨ap.ne.symm,pb⟩ px (hp.trans eq.symm)
    exact hf.validAt ⟨ax.ne.symm,xb⟩ (le cx.symm) (eq.trans col)
  obtain ⟨y,hy,py⟩ := mem_contact.mp right
  obtain ⟨hs,hc⟩ := mem_inter.mp hy
  obtain ⟨_,_,ay,by'⟩ := (mem_shore F).mp hs
  rw [common3_rotate F b c a,common3_rotate F a b c] at hc
  rcases two y ay by'.ne.symm hc with eq | eq
  · exact rep.right.2 _ by' ay.ne.symm eq
  exact hf.validAt ⟨ap.ne.symm,pb⟩ py (hp.trans eq.symm)

end Erdos917
