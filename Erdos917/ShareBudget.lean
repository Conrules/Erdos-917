import Erdos917.ShareArcs
import Erdos917.GroupRest

/-!
# A common pair of row shares for both edge sums and the flow budget
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] (F : SimpleGraph V) {A W X D : Finset V}
    {m c T U H n p q : ℝ}

omit [Fintype V] in
theorem cross_from_holes (A X : Finset V) :
    (A.card:ℝ)*X.card - holes F A X = ∑ x ∈ X, ((A.filter (F.Adj x)).card : ℝ) := by
  have counts (x) (_ : x ∈ X) :
      ((A.filter (F.Adj x)).card : ℝ) + lackIn F A x = A.card := by
    exact_mod_cast card_filter_add_card_filter_not (s:=A) (F.Adj x)
  have total := sum_congr (rfl : X = X) counts
  rw [sum_add_distrib,sum_const,nsmul_eq_mul] at total
  rw [holes_reverse F A X]
  rw [holes,Nat.cast_sum]
  linarith only [total]

theorem shared_budget {B : Finset V}
    (dw : Disjoint D (A ∪ X)) (db : Disjoint (D ∪ (A ∪ X)) B)
    (dis : Disjoint A X) (budget : extraCost F X c ≤ H)
    (cross : (A.card:ℝ)*X.card - holes F A X ≤ X.card*(m+p)+(A.card-m)*q)
    (inside : internalArcs F X ≤ 2*X.card*q) :
    let g := (A.card:ℝ)+X.card
    (holes F D (A ∪ X):ℝ)+holes F (A ∪ X) B ≤
      extraCost F A c+H+g*(c-g)+shoreArcs F A+2*X.card*(m+p)+2*(g-m)*q := by
  intro g
  have pay := flow_budget F dw db _ (Subset.refl _) c
  rw [card_union_of_disjoint dis,Nat.cast_add,extraCost,sum_union dis,arcs_union F dis] at pay
  unfold g
  unfold extraCost at budget ⊢
  linarith only [pay,budget,cross,inside,arcs_slack F A,
    Nat.cast_nonneg (α:=ℝ) A.card,Nat.cast_nonneg (α:=ℝ) X.card]

end Erdos917
