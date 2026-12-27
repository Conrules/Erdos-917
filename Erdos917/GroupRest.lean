import Erdos917.GroupFlow
import Erdos917.RestShore
import Erdos917.LossSide

/-!
# Internal arcs after deleting matched vertices

The term for the small shore can be absorbed by the four units
of slack in the incoming flow bound.
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} (F : SimpleGraph V) {A X B D R : Finset V} {m : ℝ}

theorem shoreArcs_le (A : Finset V) : shoreArcs F A ≤ internalArcs F A := by
  unfold shoreArcs
  split_ifs
  · exact le_rfl
  rw [← internal_degree_sum]
  exact sum_nonneg fun _ _ => Nat.cast_nonneg _

theorem arcs_union (dis : Disjoint A X) :
    internalArcs F (A ∪ X) = internalArcs F A + internalArcs F X +
      2*((A.card : ℝ)*X.card-holes F A X) := by
  unfold internalArcs
  rw [card_union_of_disjoint dis,holes_disjoint F _ dis,holes_reverse F _ A,
    holes_reverse F _ X,holes_disjoint F A dis,holes_disjoint F X dis,holes_reverse F X A]
  push_cast
  ring

theorem arcs_after_removal (dis : Disjoint A X) (sub : R ⊆ A)
    (size : (R.card : ℝ) = A.card-2*m) :
    internalArcs F (A ∪ X) ≤ internalArcs F (R ∪ X) + shoreArcs F A +
      4*m*X.card + 2*(A.card : ℝ) := by
  have cmp : (holes F R X : ℝ) ≤ holes F A X :=
    Nat.cast_le.mpr (holes_mono le_rfl sub (Subset.refl X))
  rw [arcs_union F dis,arcs_union F (dis.mono_left sub),size]
  linarith only [cmp,shoreArcs_le F R,Accounts.arcs_nonneg F R,arcs_slack F A]

variable [Fintype V] {a b : V}

theorem group_after_removal (ab : a ≠ b) (keep : Disjoint (D ∪ (A ∪ X) ∪ B) {a,b})
    (dw : Disjoint D (A ∪ X)) (db : Disjoint (D ∪ (A ∪ X)) B)
    (seen : ∀ x ∈ D, F.Adj a x ∧ F.Adj b x)
    (dis : Disjoint A X) (sub : R ⊆ A) (size : (R.card : ℝ) = A.card-2*m) (d c : ℝ) :
    let g := (A.card : ℝ)+X.card
    (D.card : ℝ)*(d+g+B.card-(Fintype.card V+2)) + extraCost F D d + shoreArcs F D -
      holes F D B + holes F A B - g*(c-g) - shoreArcs F A - 4*m*X.card ≤
      extraCost F A c + extraCost F X c + internalArcs F (R ∪ X) := by
  intro g
  have left := flow_demand F ab keep dw db seen d
  have right := flow_budget F dw db A subset_union_left c
  rw [card_union_of_disjoint dis,Nat.cast_add] at left right
  rw [extraCost,sum_union dis] at right
  unfold g
  unfold extraCost at left ⊢
  linarith only [left,right,shoreArcs_le F D,arcs_after_removal F dis sub size,
    Nat.cast_nonneg (α := ℝ) A.card,Nat.cast_nonneg (α := ℝ) X.card]

end Erdos917