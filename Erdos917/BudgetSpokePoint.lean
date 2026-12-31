import Erdos917.BudgetSpoke
import Erdos917.BudgetMarked
import Erdos917.BudgetPeak

/-!
# A single column equation and the probes on a Hall subset
-/

namespace Erdos917.Budget
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} {G F : SimpleGraph V} {a b c x y p q : V}
    {A B U W S T P Q : Finset V} {d r i j : ℕ} {f g : V → V}
    {D Y : Finset V}

theorem CoverSupply.spoke_point (l : CoverSupply G a A U S P d r i)
    (an : Anchors G a b c A D) (all : ∀ y ∈ D, G.Adj b y) (crit : EdgeCritical G 5)
    (light : Light G A D d 1 (allowanceAt d r (A \ U).card i))
    (x : (↑S : Set V)) (y : (↑D : Set V)) (edge : across G S D x y) :
    Test (across G S D) (views G S P) (views G D {b}) x y := by
  obtain ⟨p,ap,br⟩ := fixed_spoke an all crit (l.side x.property) y.property edge
  have qb : b ∈ ({b} : Finset V) := mem_singleton_self _
  by_cases h : Low G A p d 1 (allowanceAt d r (A \ U).card i)
  · have pp := l.cover _ ap ⟨_,x.property,br.1.2.1.symm⟩ (.inr h)
    exact .inl (restrict_bridge l.side (Subset.refl _) pp qb br)
  · have only := (guard_of_bridge br).only light y.property h
    refine .inr (.inr ⟨⟨b,qb⟩,(all _ y.property).symm,?_⟩)
    intro v hv ne e
    exact only _ v.property hv (fun eq => ne (Subtype.ext eq)) e

theorem CoverSupply.spoke_drop (l : CoverSupply G a A U S P d r i)
    (h : CoverMatch G A U f) (quiet : ∀ y ∈ D, ¬SeesEdge G A y)
    (x : (↑S : Set V)) (y : (↑D : Set V)) (hp : p ∈ A \ U)
    (bill : billed G f p y.val = x.val) :
    CanDrop (across G S D) (views G S P) (tag P S f) x y := by
  unfold billed at bill
  split at bill
  · rename_i py
    have mem := l.internal h hp (bill.symm ▸ x.property)
    have adj : G.Adj x.val p := bill ▸ (h.edge _ hp).symm
    refine ⟨⟨p,mem⟩,adj,?_,?_⟩
    · intro u _
      change u.val = f p ↔ u = x
      rw [bill,Subtype.val_injective.eq_iff]
    · intro u up uy
      have e : G.Adj u.val y.val := uy
      exact quiet _ y.property
        ⟨u.val,l.side u.property,p,(mem_sdiff.mp hp).1,up,e.symm,py.symm⟩
  · exact ((mem_sdiff.mp hp).2 (bill.symm ▸ l.sub x.property)).elim

theorem bill_missing (h : CoverMatch G A U f) (quiet : ∀ y ∈ D, ¬SeesEdge G A y)
    (hp : p ∈ A \ U) (hy : y ∈ D) : ¬G.Adj (billed G f p y) y := by
  unfold billed
  split
  · rename_i py
    exact fun e => quiet _ hy ⟨p,(mem_sdiff.mp hp).1,f p,h.stable.sub (h.mate _ hp),
      h.edge _ hp,py.symm,e.symm⟩
  · assumption

end Erdos917.Budget
