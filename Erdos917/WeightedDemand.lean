import Erdos917.WeightedRows
import Erdos917.PriceDemand

/-!
# A weighted estimate for missing pairs between the extra rows and the third shore
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] (F : SimpleGraph V) {A W X D : Finset V}
    {m c T U H n p q : ℝ}

theorem weighted_demand (dis : Disjoint A X) (dw : Disjoint (A ∪ X) D)
    (size : ((A ∪ X).card : ℝ) ≤ c)
    (prices : Concentration.Prices F (fun x => cost F 4 x-c) X T T)
    (bill : ∀ x ∈ X, RowPrice m (A.filter (F.Adj x)).card T (cost F 4 x-c) U)
    (part : extraCost F X c ≤ H) (hm : 0 ≤ m) (len : (A.card : ℝ) ≤ n)
    (left : RowShare T U n p) (right : RowShare T H X.card q) (t : ℝ) :
    (holes F X D : ℝ) ≤ (1-t)^2*H+(X.card-q)*(t^2*T+c-(A ∪ X).card+m)+
      X.card*p+(X.card-q+(D.card:ℝ))*q := by
  obtain ⟨v,hv⟩ := row_weights_exist prices right part
  have deg := weighted_degree hv.non hv.cliques hv.mass
  let b := c-(A ∪ X).card+m
  have pay (x) (hx : x ∈ X) :
      (lackIn F D x : ℝ) ≤ (1-t)^2*(cost F 4 x-c)+v x*(t^2*T+b-D.card)+
        (p+D.card)+v x*((X.filter (F.Adj x)).card:ℝ) := by
    have ln : ((A.filter (F.Adj x)).card:ℝ) ≤ n :=
      (Nat.cast_le.mpr (card_filter_le _ _)).trans len
    have pe : 0 ≤ cost F 4 x-c := prices.non x hx
    apply (bill x hx).discounted left hm ln (hv.non x hx) (hv.top x hx) (hv.pay x hx) pe
    · have cap := demand_cap F dw size (sub_nonneg.mp pe)
      have lim : truncated F (A ∪ X) D x ≤ (((A ∪ X).filter (F.Adj x)).card:ℝ) :=
        min_le_left _ _
      rw [filter_union,card_union_of_disjoint
        (dis.mono (filter_subset _ _) (filter_subset _ _)),Nat.cast_add] at lim
      unfold b
      linarith only [cap,lim]
    exact Nat.cast_le.mpr (card_filter_le _ _)
  have raw := sum_le_sum pay
  rw [← Nat.cast_sum,sum_add_distrib,sum_add_distrib,sum_add_distrib,
    ← mul_sum,← sum_mul,hv.mass,sum_const,nsmul_eq_mul] at raw
  unfold holes
  unfold b at raw
  unfold extraCost at part
  linarith only [raw,deg,mul_le_mul_of_nonneg_left part (sq_nonneg (1-t))]

end Erdos917
