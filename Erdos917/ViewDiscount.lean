import Erdos917.ViewFloor

/-!
# The shortfall at a cheapest exterior vertex with two reserved matchings
-/

namespace Erdos917.Cheap
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] {F : SimpleGraph V}
    {B I J : Finset V} {p e q d : ℝ}

theorem discounted_reserve (F : SimpleGraph V) (B I J : Finset V)
    {D H m l : ℝ} (non : 0 ≤ D+H)
    (left : ∀ x ∈ B, ∀ v : ℝ, 0 ≤ v → v + cost F 4 x = d →
      (((I.filter (F.Adj x)).card:ℝ)-m)*v ≤ D)
    (right : ∀ x ∈ B, ∀ v : ℝ, 0 ≤ v → v + cost F 4 x = d →
      (((J.filter (F.Adj x)).card:ℝ)-l)*v ≤ H)
    (ij : Disjoint I J) (sep : Disjoint B (I ∪ J))
    (edge : ∀ x ∈ B, ∀ z ∈ B ∪ (I ∪ J), F.Adj x z → e+q ≤ cost F 4 x+cost F 4 z)
    (lo : d ≤ e) (hi : d ≤ q) {k a : ℝ} (hk : 0 ≤ k) (top : k ≤ 2)
    (size : a ≤ (B.card : ℝ)+I.card+J.card-m-l-d) :
    0 ≤ 4*k*(extraCost F B p+k*(D+H)-B.card*(d-p))+
      ((B.card : ℝ)-k*a)^2 := by
  have zero := non
  by_cases high : ∀ x ∈ B, d ≤ cost F 4 x
  · have cost : (B.card : ℝ)*(d-p) ≤ extraCost F B p := by
      have sum := sum_le_sum (s := B) fun z hz => sub_le_sub_right (high z hz) p
      rwa [sum_const,nsmul_eq_mul] at sum
    exact add_nonneg (mul_nonneg (by positivity)
      (sub_nonneg.mpr (cost.trans (le_add_of_nonneg_right (mul_nonneg hk zero))))) (sq_nonneg _)
  push Not at high
  obtain ⟨y,hy,hy'⟩ := high
  obtain ⟨x,hx,best⟩ := exists_min_image B (cost F 4) ⟨y,hy⟩
  let u := d-cost F 4 x
  have hu : 0 ≤ u := sub_nonneg.mpr ((best y hy).trans hy'.le)
  have bpay := degree_bill F B x (fun z => cost F 4 z-cost F 4 x)
    (fun z hz => sub_nonneg.mpr (best z hz)) (k*u) (by
      intro z hz xz
      have pay := edge x hx z (mem_union_left _ hz) xz
      have each : 2*u ≤ cost F 4 z-cost F 4 x := by
        unfold u
        linarith only [lo,hi,pay]
      exact (mul_le_mul_of_nonneg_right top hu).trans each)
  have ipay := left x hx u hu (by unfold u; ring)
  have jpay := right x hx u hu (by unfold u; ring)
  have degree : a+u+m+l ≤ ((B.filter (F.Adj x)).card : ℝ)+
      (I.filter (F.Adj x)).card+(J.filter (F.Adj x)).card := by
    have raw := demand_row_budget F (show Disjoint (B ∪ (I ∪ J)) ∅ by simp) x
    rw [filter_union,filter_union,card_union_of_disjoint sep,card_union_of_disjoint ij,
      card_union_of_disjoint ((sep.mono (filter_subset _ _) (union_subset_union
        (filter_subset _ _) (filter_subset _ _)))),
      card_union_of_disjoint (ij.mono (filter_subset _ _) (filter_subset _ _))] at raw
    simp only [lackIn,filter_empty,card_empty,Nat.cast_zero,Nat.cast_add] at raw
    unfold u
    linarith only [raw,size]
  have eq : (∑ z ∈ B, (cost F 4 z-cost F 4 x)) =
      extraCost F B p - B.card*(d-p) + B.card*u := by
    rw [extraCost_eq,sum_sub_distrib,sum_const,nsmul_eq_mul]
    unfold u
    ring
  rw [eq] at bpay
  have key : k*u*(a+u) ≤ extraCost F B p-B.card*(d-p)+B.card*u+
      k*(D+H) := by
    linarith only [bpay,mul_le_mul_of_nonneg_left ipay hk,mul_le_mul_of_nonneg_left jpay hk,
      mul_le_mul_of_nonneg_left degree (mul_nonneg hk hu)]
  linarith only [mul_le_mul_of_nonneg_left key hk,sq_nonneg (2*k*u-B.card+k*a)]

end Erdos917.Cheap