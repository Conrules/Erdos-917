import Erdos917.BudgetProduct
import Erdos917.Bills

/-!
# Low-degree witnesses and the vertices of an internal cover
-/

namespace Erdos917.Budget
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} {G F : SimpleGraph V} {a b c x y p q : V}
    {A B U W S T P Q : Finset V} {d r i j : ℕ} {f g : V → V}

/-- Full threshold credit for vertices in the cover, and fractional
credit for the remaining reserve. -/
def allowanceAt (d r k i : ℕ) := r * i + (d-r) * k

/-- A Hall deficiency on S can be used together with internal edges.
Here U is a maximum independent set of A and S is a subset of U. -/
structure CoverSupply (G : SimpleGraph V) (a : V) (A U S P : Finset V) (d r i : ℕ) : Prop where
  miss : ∀ z ∈ A, ¬ G.Adj a z
  stable : MaxStable G A U
  sub : S ⊆ U
  floor : (A \ U).card ≤ i
  count : i + P.card ≤ S.card + (A \ U).card
  cover : ∀ p, ¬G.Adj a p → (∃ u ∈ S, G.Adj u p) →
    (p ∈ A ∨ Low G A p d 1 (allowanceAt d r (A \ U).card i)) → p ∈ P

theorem CoverSupply.side (l : CoverSupply G a A U S P d r i) : S ⊆ A :=
  Subset.trans l.sub l.stable.sub

theorem CoverSupply.le (l : CoverSupply G a A U S P d r i) : i ≤ A.card := by
  have c := l.count
  have t := card_le_card l.sub
  have k := card_sdiff_add_card_eq_card l.stable.sub
  omega

theorem CoverSupply.internal (l : CoverSupply G a A U S P d r i) (h : CoverMatch G A U f)
    (hp : p ∈ A \ U) (inS : f p ∈ S) : p ∈ P :=
  l.cover p (l.miss p (mem_sdiff.mp hp).1) ⟨f p,inS,(h.edge _ hp).symm⟩
    (.inl (mem_sdiff.mp hp).1)

theorem CoverSupply.small (l : CoverSupply G a A U S P d r i)
    (ap : ¬G.Adj a p) (xS : x ∈ S) (xp : G.Adj x p) (low : Low G A p d r i) :
    p ∈ P := by
  refine l.cover p ap ⟨x,xS,xp⟩ (.inr ?_)
  unfold Low at low ⊢
  unfold allowanceAt
  rw [Nat.mul_one,Nat.mul_add,← Nat.mul_assoc]
  omega

end Erdos917.Budget
