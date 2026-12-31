import Erdos917.BudgetLines
import Erdos917.BudgetCuts

/-!
# A product of two reserves when both missing degrees are small
-/

namespace Erdos917.Budget
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} {G F : SimpleGraph V} {a b c x y p q : V}
    {A B S T P Q : Finset V} {d r i j : ℕ}

/-- S is the part used for the rank calculation. A is the larger part
on which one measures the degrees of the potential witnesses. -/
structure Supply (G : SimpleGraph V) (a : V) (A S P : Finset V) (d r i : ℕ) : Prop where
  sub : S ⊆ A
  count : i + P.card ≤ S.card
  cover : ∀ p, ¬G.Adj a p → (∃ u ∈ S, G.Adj u p) → Low G A p d r i → p ∈ P

theorem point (cut : Cuts G a b A B)
    (l : Supply G a A S P d r i) (m : Supply G b B T Q d r j)
    (la : Light G A B d r i) (lb : Light G B A d r j)
    (x : (↑S : Set V)) (y : (↑T : Set V)) (edge : across G S T x y) :
    Test (across G S T) (views G S P) (views G T Q) x y := by
  have hx := l.sub x.property
  have hy := m.sub y.property
  obtain ⟨p,q,ap,bq,br⟩ := cut _ hx _ hy edge
  have xp := br.1.2.1.symm
  have yq := br.1.2.2.2.1.symm
  have lp := l.cover p ap ⟨x.val,x.property,xp⟩
  have lq := m.cover q bq ⟨y.val,y.property,yq⟩
  have g := guard_of_bridge br
  by_cases hp : Low G A p d r i
  · by_cases hq : Low G B q d r j
    · exact .inl (restrict_bridge l.sub m.sub (lp hp) (lq hq) br)
    · have only := g.swap.only lb hx hq
      refine .inr (.inl ⟨⟨p,lp hp⟩,xp,?_⟩)
      intro u hu ne e
      have uy : G.Adj u.val y.val := e
      exact only _ (l.sub u.property) hu (fun k => ne (Subtype.ext k)) uy.symm
  · have only := g.only la hy hp
    have hq := only_low lb hx only
    refine .inr (.inr ⟨⟨q,lq hq⟩,yq,?_⟩)
    intro v hv ne e
    exact only _ (m.sub v.property) hv (fun k => ne (Subtype.ext k)) e

theorem rank (cut : Cuts G a b A B)
    (l : Supply G a A S P d r i) (m : Supply G b B T Q d r j)
    (la : Light G A B d r i) (lb : Light G B A d r j) :
    i * j ≤ holes G S T := by
  have z := test_product (point cut l m la lb)
  have coe (D : Finset V) : Fintype.card (↑D : Set V) = D.card := by
    exact Fintype.card_coe D
  rw [holes_across,coe S,coe T,Fintype.card_coe,Fintype.card_coe] at z
  exact (Nat.mul_le_mul (Nat.le_sub_of_add_le l.count) (Nat.le_sub_of_add_le m.count)).trans z

end Erdos917.Budget
