import Erdos917.FloorBudget

/-!
# A reserve outside all four parts of a triangle

Only the global minimum price is used on the exterior. The
shift in the order pays for shores of size at most two.
-/

namespace Erdos917.Accounts
open SimpleGraph Finset EdgeRows
open scoped Classical

variable {V : Type*} [Fintype V] {F : SimpleGraph V} {a b c : V} {P r : ℝ}

noncomputable def floorPool (F : SimpleGraph V) (a b c : V) (P : ℝ) : ℝ :=
  0.3949*((Fintype.card V : ℝ)+2)^2 - (Fintype.card V+2)*P -
    extraCost F (fourParts F a b c) P

theorem floor_pool_bound (low : totalCost F 4 < 0.3949*(Fintype.card V : ℝ)^2)
    (hp : ∀ x, P ≤ cost F 4 x) (ha : 2*cost F 4 a ≤ 0.8*((Fintype.card V : ℝ)+2))
    {Y : Finset V} (dis : Disjoint (fourParts F a b c) Y) :
    extraCost F Y P + ((Fintype.card V : ℝ)+2)/2 ≤ floorPool F a b c P := by
  have sub : extraCost F (fourParts F a b c ∪ Y) P ≤ extraCost F univ P :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ => sub_nonneg.mpr (hp x)
  rw [extraCost_eq F univ,card_univ] at sub
  change extraCost F (fourParts F a b c ∪ Y) P ≤ totalCost F 4 - Fintype.card V * P at sub
  unfold floorPool
  unfold extraCost at sub ⊢
  rw [sum_union dis] at sub
  have aa : (4 : ℝ) ≤ cost F 4 a := by unfold cost; norm_cast; omega
  linarith only [sub,low,hp a,ha,aa]

theorem floor_pool_small (low : totalCost F 4 < 0.3949*(Fintype.card V : ℝ)^2)
    (hp : ∀ x, P ≤ cost F 4 x) (ha : 2*cost F 4 a ≤ 0.8*((Fintype.card V : ℝ)+2))
    (b c : V) : ((Fintype.card V : ℝ)+2)/2 ≤ floorPool F a b c P := by
  simpa only [extraCost,sum_empty,zero_add] using
    floor_pool_bound low hp ha (b := b) (c := c) (Y := ∅) (by simp)

theorem floor_pool_total (F : SimpleGraph V) (a b c : V)
    (price : ∀ z ∈ common3 F a b c, r ≤ cost F 4 z) :
    floorPool F a b c P + (common3 F a b c).card * (r-P) ≤
      0.3949*((Fintype.card V : ℝ)+2)^2 - (Fintype.card V+2)*P -
        (extraCost F (shore F a b c) P + extraCost F (shore F b c a) P +
          extraCost F (shore F c a b) P) := by
  have d₁ : Disjoint (shore F a b c) (shore F b a c) := by
    simp only [Finset.disjoint_left,mem_shore]
    tauto
  have d₂ : Disjoint (shore F a b c ∪ shore F b a c) (shore F c a b) := by
    simp only [Finset.disjoint_left,mem_union,mem_shore]
    tauto
  have d₃ : Disjoint (shore F a b c ∪ shore F b a c ∪ shore F c a b) (common3 F a b c) := by
    simp only [Finset.disjoint_left,mem_union,mem_shore,mem_common3]
    tauto
  have pay := reserve_cost (r := P) F price
  rw [shore_swap F b c a]
  unfold floorPool fourParts
  unfold extraCost at pay ⊢
  rw [sum_union d₃,sum_union d₂,sum_union d₁]
  linarith only [pay]

end Erdos917.Accounts