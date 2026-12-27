import Erdos917.CenterLimit

/-!
# Keeping the exact cost at a minimum-sum triangle

The budget includes two copies of the first anchor cost, in line
with the shifted order. The excess on the three single-anchor
classes is part of a single exterior reserve.
-/

namespace Erdos917.Accounts
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] {F : SimpleGraph V} {a b c : V} {P r : ℝ}

noncomputable def centerCost (F : SimpleGraph V) (a : V) :=
  totalCost F 4 + 2*cost F 4 a

noncomputable def centerPool (F : SimpleGraph V) (a b c : V) (P : ℝ) :=
  centerCost F a - (Fintype.card V+2)*P - extraCost F (fourParts F a b c) P

theorem center_bound {D : ℝ}
    (low : totalCost F 4 < D*(Fintype.card V : ℝ)^2)
    (ha : 2*cost F 4 a ≤ 0.8*(Fintype.card V+2 : ℝ)) (ld : 0.3 ≤ D) :
    centerCost F a < D*((Fintype.card V : ℝ)+2)^2 := by
  have four : 4 ≤ cost F 4 a := by unfold cost; norm_cast; omega
  unfold centerCost
  linarith only [low,ha,ld,four,mul_le_mul_of_nonneg_right ld
    (Nat.cast_nonneg (α := ℝ) (Fintype.card V))]

theorem center_budget (hp : ∀ z, P ≤ cost F 4 z) (a b c : V)
    {Y : Finset V} (dis : Disjoint (fourParts F a b c) Y) :
    extraCost F Y P ≤ centerPool F a b c P := by
  have sub : extraCost F (fourParts F a b c ∪ Y) P ≤ extraCost F univ P :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ => sub_nonneg.mpr (hp x)
  rw [extraCost_eq F univ,card_univ] at sub
  change extraCost F (fourParts F a b c ∪ Y) P ≤ totalCost F 4 - Fintype.card V * P at sub
  unfold centerPool centerCost
  unfold extraCost at sub ⊢
  rw [sum_union dis] at sub
  linarith only [hp a,sub]

theorem center_three (hp : ∀ z, P ≤ cost F 4 z) (a b c : V) :
    extraCost F (singleView F a b c) P+extraCost F (singleView F b c a) P+
      extraCost F (singleView F c a b) P ≤ centerPool F a b c P := by
  have dis : Disjoint (fourParts F a b c)
      (singleView F a b c ∪ singleView F b c a ∪ singleView F c a b) := by
    simp only [fourParts,Finset.disjoint_left,mem_union,mem_singleView,mem_common3,mem_shore]
    tauto
  have ab : Disjoint (singleView F a b c) (singleView F b c a) := by
    simp only [Finset.disjoint_left,mem_singleView]
    tauto
  have abc : Disjoint (singleView F a b c ∪ singleView F b c a) (singleView F c a b) := by
    simp only [Finset.disjoint_left,mem_union,mem_singleView]
    tauto
  have bound := center_budget hp a b c dis
  unfold extraCost at bound ⊢
  rwa [sum_union abc,sum_union ab] at bound

theorem center_total (F : SimpleGraph V) (a b c : V)
    (price : ∀ z ∈ common3 F a b c, r ≤ cost F 4 z) :
    centerPool F a b c P + (common3 F a b c).card * (r-P) ≤
      centerCost F a - (Fintype.card V+2)*P -
        (extraCost F (shore F a b c) P + extraCost F (shore F b c a) P +
          extraCost F (shore F c a b) P) := by
  have h := floor_pool_total (P := P) F a b c price
  unfold floorPool at h
  unfold centerPool
  linarith only [h]

end Erdos917.Accounts