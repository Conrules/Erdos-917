import Erdos917.DoubleArcs
import Erdos917.ShareBudget

/-!
# A quadratic deduction from the internal edge budget
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {τ : ℕ} {b : V}
    {A X W D B : Finset V} {u c T H q p m : ℝ}

theorem TriangleRate.discount (rate : TriangleRate F τ) (lim : τ ≤ 800)
    (crit : EdgeCritical G 5) (scr : Screened G F)
    (minimum : ∀ x, u ≤ cost F 4 x) (uc : u ≤ c)
    (floor : ∀ x ∈ X, c ≤ cost F 4 x) (adj : ∀ x ∈ X, F.Adj b x)
    (price : T ≤ u+(τ : ℝ)/1000*(Fintype.card V+2)-2*c-cost F 4 b)
    (budget : extraCost F X c ≤ H) (share : RowShare T H X.card q) :
    3*internalArcs F X ≤ 6*X.card*q-4*q^2 := by
  have a := rate.prices lim crit scr.toCoupled scr.le minimum uc floor adj price
  exact share.discount (a.charged budget)

theorem TriangleRate.discount_optimal (rate : TriangleRate F τ) (lim : τ ≤ 800)
    (crit : EdgeCritical G 5) (scr : Screened G F)
    (minimum : ∀ x, u ≤ cost F 4 x) (uc : u ≤ c)
    (floor : ∀ x ∈ X, c ≤ cost F 4 x) (adj : ∀ x ∈ X, F.Adj b x)
    (price : T ≤ u+(τ : ℝ)/1000*(Fintype.card V+2)-2*c-cost F 4 b)
    (budget : extraCost F X c ≤ H) (share : RowShare T H X.card q) :
    let t := min q (2*X.card/3)
    2*internalArcs F X ≤ 4*X.card*t-3*t^2 := by
  have a := rate.prices lim crit scr.toCoupled scr.le minimum uc floor adj price
  exact share.optimize (a.charged budget)

theorem reduced_budget
    (dw : Disjoint D (A ∪ X)) (db : Disjoint (D ∪ (A ∪ X)) B)
    (dis : Disjoint A X) (budget : extraCost F X c ≤ H)
    (inside : 3*internalArcs F X ≤ 6*X.card*q-4*q^2) :
    let g := (A.card:ℝ)+X.card
    let K := (A.card:ℝ)*X.card - holes F A X
    3*((holes F D (A ∪ X):ℝ)+holes F (A ∪ X) B)+4*q^2 ≤
      3*(extraCost F A c+H+g*(c-g)+shoreArcs F A+2*K+2*X.card*q) := by
  intro g K
  have pay := flow_budget F dw db _ (Subset.refl _) c
  rw [card_union_of_disjoint dis,Nat.cast_add,extraCost,sum_union dis,arcs_union F dis] at pay
  unfold g K
  unfold extraCost at budget ⊢
  linarith only [pay,budget,inside,arcs_slack F A,
    Nat.cast_nonneg (α:=ℝ) A.card,Nat.cast_nonneg (α:=ℝ) X.card]

end Erdos917
