import Erdos917.DemandBatch

/-!
# Lowering the price of an entire class from its least costly member

Every neighbor of a cheapest member must make up for its shortfall.
Inside the same class the neighbor pays twice the shortfall.
-/

namespace Erdos917.Cheap
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] {F : SimpleGraph V}
    {B I J : Finset V} {p e q d : ℝ}

omit [Fintype V] in
theorem degree_bill (F : SimpleGraph V) (U : Finset V) (x : V)
    (w : V → ℝ) (hw : ∀ z ∈ U, 0 ≤ w z) (price : ℝ)
    (adj : ∀ z ∈ U, F.Adj x z → price ≤ w z) :
    price*((U.filter (F.Adj x)).card : ℝ) ≤ ∑ z ∈ U, w z := by
  have bound := sum_le_sum (s := U.filter (F.Adj x))
    (fun z hz => adj z (mem_filter.mp hz).1 (mem_filter.mp hz).2)
  rw [sum_const,nsmul_eq_mul,mul_comm] at bound
  exact bound.trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun z hz _ => hw z hz))

theorem reserve (F : SimpleGraph V) (B I J : Finset V)
    (ie : ∀ z ∈ I, e ≤ cost F 4 z) (jq : ∀ z ∈ J, q ≤ cost F 4 z)
    (ij : Disjoint I J) (sep : Disjoint B (I ∪ J))
    (edge : ∀ x ∈ B, ∀ z ∈ B ∪ (I ∪ J), F.Adj x z → e+q ≤ cost F 4 x+cost F 4 z)
    (lo : d ≤ e) (hi : d ≤ q) {k a : ℝ} (hk : 0 ≤ k) (top : k ≤ 2)
    (size : a ≤ (B.card : ℝ)+I.card+J.card-d) :
    0 ≤ 4*k*(extraCost F B p+k*(extraCost F I e+extraCost F J q)-B.card*(d-p))+
      ((B.card : ℝ)-k*a)^2 := by
  have zero : 0 ≤ extraCost F I e+extraCost F J q :=
    add_nonneg (sum_nonneg fun z hz => sub_nonneg.mpr (ie z hz))
      (sum_nonneg fun z hz => sub_nonneg.mpr (jq z hz))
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
  have ipay := degree_bill F I x (fun z => cost F 4 z-e)
    (fun z hz => sub_nonneg.mpr (ie z hz)) u (by
      intro z hz xz
      unfold u
      linarith only [edge x hx z (mem_union_right _ (mem_union_left _ hz)) xz,hi])
  have jpay := degree_bill F J x (fun z => cost F 4 z-q)
    (fun z hz => sub_nonneg.mpr (jq z hz)) u (by
      intro z hz xz
      unfold u
      linarith only [edge x hx z (mem_union_right _ (mem_union_right _ hz)) xz,lo])
  have degree : a+u ≤ ((B.filter (F.Adj x)).card : ℝ)+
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
      k*(extraCost F I e+extraCost F J q) := by
    unfold extraCost at *
    linarith only [bpay,mul_le_mul_of_nonneg_left ipay hk,mul_le_mul_of_nonneg_left jpay hk,
      mul_le_mul_of_nonneg_left degree (mul_nonneg hk hu)]
  linarith only [mul_le_mul_of_nonneg_left key hk,sq_nonneg (2*k*u-B.card+k*a)]

end Erdos917.Cheap