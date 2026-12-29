import Erdos917.DoubleBudget

/-!
# Count the single-anchor rows separately and retain both enlargements
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] (F : SimpleGraph V)
    {A X B Y D W Z : Finset V} {c H q : ℝ}

theorem single_budget (dw : Disjoint D (A ∪ X)) (db : Disjoint (D ∪ (A ∪ X)) B)
    (dis : Disjoint A X) (budget : extraCost F X c ≤ H)
    (inside : 3*internalArcs F X ≤ 6*X.card*q-4*q^2) :
    let g := (A.card:ℝ)+X.card
    let K := (A.card:ℝ)*X.card - holes F A X
    3*((holes F D X:ℝ)+holes F X B)+4*q^2 ≤
      3*(H+X.card*(c-g)+K+2*X.card*q) := by
  intro g K
  obtain ⟨da,dx⟩ := disjoint_union_right.mp dw
  have xb : Disjoint (D ∪ X) B :=
    db.mono_left (union_subset_union (Subset.refl D) subset_union_right)
  have xa : Disjoint (D ∪ X) A := disjoint_union_left.mpr ⟨da,dis.symm⟩
  have pay := flow_budget F dx (disjoint_union_right.mpr ⟨xa,xb⟩) X (Subset.refl _) c
  have ab : Disjoint A B := db.mono_left (subset_union_left.trans subset_union_right)
  rw [holes_disjoint F X ab,holes_reverse F X A,Nat.cast_add] at pay
  unfold g K
  linarith only [pay,budget,inside,Nat.cast_nonneg (α:=ℝ) X.card]

omit [Fintype V] in
theorem holes_rectangle (ab : Disjoint A X) (by' : Disjoint B Y) :
    (holes F (A ∪ X) (B ∪ Y) : ℝ) =
      (holes F A B : ℝ)+holes F A Y+holes F X B+holes F X Y := by
  rw [holes_reverse F (A ∪ X),holes_disjoint F _ ab,
    holes_reverse F (B ∪ Y) A,holes_reverse F (B ∪ Y) X,
    holes_disjoint F A by',holes_disjoint F X by']
  push_cast
  ring

theorem two_shores_need {a b : V} (ab : a ≠ b) (keep : Disjoint (D ∪ (A ∪ X) ∪ (B ∪ Y)) {a,b})
    (dw : Disjoint D (A ∪ X)) (db : Disjoint (D ∪ (A ∪ X)) (B ∪ Y))
    (seen : ∀ x ∈ D, F.Adj a x ∧ F.Adj b x)
    (ax : Disjoint A X) (by' : Disjoint B Y) (d : ℝ) :
    (D.card:ℝ)*(d+((A.card:ℝ)+X.card)+((B.card:ℝ)+Y.card)-(Fintype.card V+2))+
        extraCost F D d+shoreArcs F D ≤
      (holes F D A:ℝ)+holes F D X+holes F D B+holes F D Y := by
  have pay := flow_demand F ab keep dw db seen d
  rw [card_union_of_disjoint ax,card_union_of_disjoint by',
    holes_disjoint F D ax,holes_disjoint F D by'] at pay
  push_cast at pay
  linarith only [pay,shoreArcs_le F D]

end Erdos917
