import Erdos917.BudgetWindow

/-!
# Recovering the entries on a smaller pair of row sets
-/

namespace Erdos917.Budget
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} {G F : SimpleGraph V} {a b c x y p q : V}
    {A B U W S T P Q C : Finset V} {d r i j : ℕ} {f g : V → V}

theorem CoverSupply.window_point (cut : Cuts G a b A B)
    (l : CoverSupply G a A U S P d r i) (m : CoverSupply G b B W T Q d r j)
    (hd : 0 < d) (rate : r ≤ d) (half : d ≤ 2*r) (most : (B \ W).card < j)
    (la : Window G A U W d r i) (lb : Window G B W U d r j)
    (x : (↑S : Set V)) (y : (↑T : Set V)) (edge : across G S T x y) :
    Test (across G S T) (views G S P) (views G T Q) x y := by
  have hx := l.sub x.property
  have hy := m.sub y.property
  obtain ⟨p,q,ap,bq,br⟩ := cut _ (l.stable.sub hx) _ (m.stable.sub hy) edge
  have xp := br.1.2.1.symm
  have yq := br.1.2.2.2.1.symm
  have lp := l.cover p ap ⟨_,x.property,xp⟩
  have lq := m.cover q bq ⟨_,y.property,yq⟩
  have g := guard_of_bridge br
  by_cases hp : Low G A p d 1 (allowanceAt d r (A \ U).card i)
  · by_cases hq : Low G B q d 1 (allowanceAt d r (B \ W).card j)
    · exact .inl (restrict_bridge l.side m.side (lp (.inr hp)) (lq (.inr hq)) br)
    · have only := (g.swap.restrict l.stable.sub).only lb hx hq
      refine .inr (.inl ⟨⟨p,lp (.inr hp)⟩,xp,?_⟩)
      intro u hu ne e
      exact only _ (l.sub u.property) hu (fun k => ne (Subtype.ext k))
        (SimpleGraph.Adj.symm e)
  · have only := (g.restrict m.stable.sub).only la hy hp
    have hq := window_low hd rate half most lb hx only
    refine .inr (.inr ⟨⟨q,lq (.inr hq)⟩,yq,?_⟩)
    intro v hv ne e
    exact only _ (m.sub v.property) hv (fun k => ne (Subtype.ext k)) e

theorem CoverSupply.window_drop (l : CoverSupply G a A U S P d r i)
    (hd : 0 < d) (rate : r ≤ d) (half : d ≤ 2*r) (more : (A \ U).card < i)
    (la : Window G A U W d r i) (sub : T ⊆ W)
    (x : (↑S : Set V)) (y : (↑T : Set V))
    (h : RecoverAt G G a U f x.val y.val) :
    CanDrop (across G S T) (views G S P) (tag P S f) x y := by
  obtain ⟨p,no,eq,xp,off⟩ := h
  have low := window_low (x := x.val) (p := p) hd rate half more la (sub y.property)
    (fun u hu up _ e => off u hu up e.symm)
  have pp := l.cover p no ⟨_,x.property,xp⟩ (Or.inr low)
  refine ⟨⟨p,pp⟩,xp,?_,fun u hu => off _ (l.sub u.property) hu⟩
  intro u _
  change u.val = f p ↔ u = x
  rw [eq,Subtype.val_injective.eq_iff]

end Erdos917.Budget
