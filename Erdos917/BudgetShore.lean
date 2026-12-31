import Erdos917.BudgetExact
import Erdos917.BudgetObstruction

/-!
# A missing-pair theorem stated with the matching numbers on the two shores
-/

namespace Erdos917.Budget
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} {G F : SimpleGraph V} {a b c x y p q : V}
    {A B U W S T P Q : Finset V} {d r i j : ℕ} {f g : V → V}
    {K L R X Y C : Finset V} {n k t : ℕ}

variable [Fintype V]

theorem Admissible.product (an : Anchors F a b c A B)
    (crit : EdgeCritical G 5) (le : F ≤ G) (nar : Narrow G F)
    (left : MaxStable G A U) (right : MaxStable G B W)
    (ma : ∀ z ∈ A, ¬G.Adj a z) (mb : ∀ z ∈ B, ¬G.Adj b z)
    (l : Admissible G a A U d r i) (m : Admissible G b B W d r j)
    (hd : 0 < d) (rate : r ≤ d) (half : d ≤ 2*r) :
    r * (i*j) ≤ d * holes G A B := by
  obtain ⟨_,_,u⟩ := l.supply left ma
  obtain ⟨_,_,w⟩ := m.supply right mb
  exact exact_bound an crit le nar u w hd rate half

/-- At full rate take the largest admissible reserves as in Theorem F
of Seijo. There is no error term in this version. -/
theorem full_product (an : Anchors F a b c A B)
    (crit : EdgeCritical G 5) (le : F ≤ G) (nar : Narrow G F)
    (left : MaxStable G A U) (right : MaxStable G B W)
    (ma : ∀ z ∈ A, ¬G.Adj a z) (mb : ∀ z ∈ B, ¬G.Adj b z)
    (l : Largest G a A U 1 1 i) (m : Largest G b B W 1 1 j) :
    i*j ≤ holes G A B := by
  simpa using Admissible.product an crit le nar left right ma mb
    l.toAdmissible m.toAdmissible (by decide) (by decide) (by decide)

theorem half_product (an : Anchors F a b c A B)
    (crit : EdgeCritical G 5) (le : F ≤ G) (nar : Narrow G F)
    (left : MaxStable G A U) (right : MaxStable G B W)
    (ma : ∀ z ∈ A, ¬G.Adj a z) (mb : ∀ z ∈ B, ¬G.Adj b z)
    (l : Largest G a A U 2 1 i) (m : Largest G b B W 2 1 j) :
    i*j ≤ 2 * holes G A B := by
  simpa using Admissible.product an crit le nar left right ma mb
    l.toAdmissible m.toAdmissible (by decide) (by decide) (by decide)

end Erdos917.Budget
