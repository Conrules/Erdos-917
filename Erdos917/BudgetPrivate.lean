import Erdos917.BudgetCover

/-!
# Private neighbors of vertices seeing an internal edge
-/

namespace Erdos917.Budget
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} {G F : SimpleGraph V} {a b c x y p q : V}
    {A B U W S T P Q : Finset V} {d r i j : ℕ} {f g : V → V}

/-- The witness can be required to miss the anchor in G itself. -/
theorem private_miss (an : Anchors F a b c A B) (crit : EdgeCritical G 5)
    (le : F ≤ G) (nar : Narrow G F) (hx : x ∈ A) :
    ∃ p, ¬G.Adj a p ∧ G.Adj x p ∧
      ∀ y ∈ A, SeesEdge G B y → G.Adj y p → y = x := by
  obtain ⟨g,hg,eq⟩ := an.forced crit le nar hx
  obtain ⟨p,adj,same⟩ := hg.flip.blocker crit.obstructed (g a)
  have xa : x ≠ a := fun e => (an.outside x (.inl e)).1 hx
  refine ⟨p,fun ep => hg.validAt ⟨an.ac.ne,xa.symm⟩ ep same.symm,adj,?_⟩
  intro y hy sees yp
  by_contra ne
  exact hg.validAt ⟨(an.rows y hy).2.ne.symm,ne⟩ yp ((eq y hy sees ne).trans same.symm)

theorem private_low (la : Light G A B d r i) (active : SeesEdge G B x)
    (priv : ∀ y ∈ A, SeesEdge G B y → G.Adj y p → y = x) :
    Low G A p d r i := by
  obtain ⟨u,hu,v,hv,uv,_,_⟩ := active
  have k := degree_le (G := G) (p := p) (A := A) (x := x) (u := u) (v := v)
    (fun z m e ne zu zv => ne (priv _ m ⟨u,hu,v,hv,uv,zu,zv⟩ e))
  have t := Nat.mul_le_mul_left d k
  rw [Nat.mul_add,Nat.mul_one,Nat.mul_add] at t
  unfold Low
  linarith only [t,la u hu,la v hv]

theorem CoverSupply.private_unused (l : CoverSupply G a A U S P d r i)
    (h : Preferred G A B U f) (an : Anchors F a b c A B)
    (crit : EdgeCritical G 5) (le : F ≤ G) (nar : Narrow G F) (la : Light G A B d r i)
    (xs : x ∈ S) (hx : x ∈ unused A U f) (active : SeesEdge G B x) :
    ∃ p ∈ P, p ∉ A ∧ G.Adj x p ∧
      ∀ y ∈ A, SeesEdge G B y → G.Adj y p → y = x := by
  obtain ⟨t,miss,e,priv⟩ := private_miss an crit le nar (l.side xs)
  refine ⟨t,l.small miss xs e (private_low la active priv),?_,e,priv⟩
  intro ht
  have hp : t ∈ A \ U := mem_sdiff.mpr ⟨ht,fun m => l.stable.ind x (l.sub xs) t m e⟩
  have eq := priv (f t) (l.stable.sub (h.mate t hp)) (h.optimal x hx active t hp e.symm)
    (h.edge t hp).symm
  exact (mem_sdiff.mp hx).2 (mem_image.mpr ⟨t,hp,eq⟩)

end Erdos917.Budget
