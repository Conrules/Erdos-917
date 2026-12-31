import Erdos917.BudgetQuietProduct
import Erdos917.BudgetActivePrice
import Erdos917.BudgetQuietSquare

/-!
# A quadratic missing-pair test that uses only the shore sizes and external counts
-/

namespace Erdos917.Budget
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} {G F : SimpleGraph V} {a b c x y p q : V}
    {A B U W S T P Q C : Finset V} {d r i j : ℕ} {f g : V → V}
    {X Y : Finset V}

theorem quiet_test (an : Anchors F a b c A B)
    (crit : EdgeCritical G 5) (le : F ≤ G) (nar : Narrow G F)
    (l : CoverSupply G a A U S P 1 1 i) (m : CoverSupply G b B W T Q 1 1 j)
    (xa : OuterSet G a A X) (yb : OuterSet G b B Y) (u v : ℕ) :
    4*u*v*((i-(A \ U).card)*(j-(B \ W).card)+(A \ U).card*B.card+(B \ W).card*A.card) ≤
      4*u*v*(holes F A B + 2*(A \ U).card*(B \ W).card) +
      4*u^2*(holes F X A + holes F Y B + A.card + B.card) +
      (v*(B \ W).card+u*(A \ U).card)^2 + (v*(A \ U).card+u*(B \ W).card)^2 := by
  have bill := quiet_bound an crit le nar l m (by decide) (by decide) (by decide)
  have ca := active_cost an crit le nar l.stable l.miss xa
  have cb := active_cost an.reverse crit le nar m.stable m.miss yb
  have bound := quiet_eliminate u v bill (active_partition G A B)
    (active_partition G B A) ca cb
  exact bound.trans (by gcongr; exact holes_mono le (Subset.refl A) (Subset.refl B))

variable [Fintype V]

/-- Each external set can contain all vertices outside its shore other
than the missing anchor that are nonadjacent to that anchor in G. -/
theorem Admissible.quiet_test (an : Anchors F a b c A B)
    (crit : EdgeCritical G 5) (le : F ≤ G) (nar : Narrow G F)
    (left : MaxStable G A U) (right : MaxStable G B W)
    (ma : ∀ z ∈ A, ¬G.Adj a z) (mb : ∀ z ∈ B, ¬G.Adj b z)
    (l : Admissible G a A U 1 1 i) (m : Admissible G b B W 1 1 j)
    (xa : OuterSet G a A X) (yb : OuterSet G b B Y) (u v : ℕ) :
    4*u*v*((i-(A \ U).card)*(j-(B \ W).card)+(A \ U).card*B.card+(B \ W).card*A.card) ≤
      4*u*v*(holes F A B + 2*(A \ U).card*(B \ W).card) +
      4*u^2*(holes F X A + holes F Y B + A.card + B.card) +
      (v*(B \ W).card+u*(A \ U).card)^2 + (v*(A \ U).card+u*(B \ W).card)^2 := by
  obtain ⟨_,_,s⟩ := l.supply left ma
  obtain ⟨_,_,t⟩ := m.supply right mb
  exact Budget.quiet_test an crit le nar s t xa yb u v

end Erdos917.Budget
