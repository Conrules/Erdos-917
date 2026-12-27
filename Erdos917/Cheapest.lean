import Erdos917.ChainTriangle

/-!
# A minimum-sum retained triangle

Minimizing the sum over all triangles gives three simultaneous
one-vertex replacement inequalities. No greedy ordering is needed.
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] {F : SimpleGraph V} {a b c : V}

def Cheapest (F : SimpleGraph V) (a b c : V) : Prop :=
  ∀ x y z, AnchorTriple F x y z →
    cost F 4 a + cost F 4 b + cost F 4 c ≤ cost F 4 x + cost F 4 y + cost F 4 z

theorem Cheapest.rotate (h : Cheapest F a b c) : Cheapest F b c a := by
  intro x y z k
  linarith only [h x y z k]

theorem Cheapest.shore (h : Cheapest F a b c) (t : AnchorTriple F a b c) :
    ∀ x ∈ Erdos917.shore F a b c, cost F 4 a ≤ cost F 4 x := by
  intro x hx
  obtain ⟨bx,cx⟩ := ((mem_shore F).mp hx).2.2
  linarith only [h b c x ⟨t.bc,bx,cx⟩]

theorem Cheapest.common (h : Cheapest F a b c) (t : AnchorTriple F a b c) :
    ∀ x ∈ common3 F a b c, cost F 4 c ≤ cost F 4 x := by
  intro x hx
  obtain ⟨ax,bx,_⟩ := mem_common3.mp hx
  linarith only [h a b x ⟨t.ab,ax,bx⟩]

theorem AnchorTriple.cheapest (t : AnchorTriple F a b c) :
    ∃ x y z, AnchorTriple F x y z ∧ Cheapest F x y z ∧
      cost F 4 x ≤ cost F 4 y ∧ cost F 4 y ≤ cost F 4 z := by
  let T := (univ : Finset (V × V × V)).filter fun v => AnchorTriple F v.1 v.2.1 v.2.2
  have ht : T.Nonempty := ⟨(a,b,c),mem_filter.mpr ⟨mem_univ _,t⟩⟩
  obtain ⟨⟨i,j,k⟩,mem,low⟩ := exists_min_image T
    (fun v => cost F 4 v.1 + cost F 4 v.2.1 + cost F 4 v.2.2) ht
  have ti : AnchorTriple F i j k := (mem_filter.mp mem).2
  have hi : Cheapest F i j k := fun x y z p => low (x,y,z) (mem_filter.mpr ⟨mem_univ _,p⟩)
  have first {x y z : V} (p : AnchorTriple F x y z) (hp : Cheapest F x y z)
      (xy : cost F 4 x ≤ cost F 4 y) (xz : cost F 4 x ≤ cost F 4 z) :
      ∃ l m n, AnchorTriple F l m n ∧ Cheapest F l m n ∧
        cost F 4 l ≤ cost F 4 m ∧ cost F 4 m ≤ cost F 4 n := by
    rcases le_total (cost F 4 y) (cost F 4 z) with yz | zy
    · exact ⟨x,y,z,p,hp,xy,yz⟩
    refine ⟨x,z,y,⟨p.ac,p.ab,p.bc.symm⟩,?_,xz,zy⟩
    intro l m n q
    linarith only [hp l m n q]
  rcases le_total (cost F 4 i) (cost F 4 j) with ij | ji
  · rcases le_total (cost F 4 i) (cost F 4 k) with ik | ki
    · exact first ti hi ij ik
    exact first ti.rotate.rotate hi.rotate.rotate ki (ki.trans ij)
  rcases le_total (cost F 4 j) (cost F 4 k) with jk | kj
  · exact first ti.rotate hi.rotate jk ji
  exact first ti.rotate.rotate hi.rotate.rotate (kj.trans ji) kj

end Erdos917
