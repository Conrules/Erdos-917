import Erdos917.WeightedRows
import Erdos917.PriceDemand

/-!
# Keep the actual excess in the demand when pricing edges with larger weights
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] (F : SimpleGraph V) {A W X D : Finset V}
    {m c T U H n p q : ℝ}

theorem augmented_demand {e : V → ℝ} {H' : ℝ} (dis : Disjoint A X) (dw : Disjoint (A ∪ X) D)
    (size : ((A ∪ X).card : ℝ) ≤ c)
    (base : ∀ x ∈ X, c ≤ cost F 4 x) (low : ∀ x ∈ X, cost F 4 x-c ≤ e x)
    (prices : Concentration.Prices F e X T T) (fee : ∑ x ∈ X, e x ≤ H')
    (bill : ∀ x ∈ X, RowPrice m (A.filter (F.Adj x)).card T (e x) U)
    (part : extraCost F X c ≤ H) (hm : 0 ≤ m) (len : (A.card : ℝ) ≤ n)
    (left : RowShare T U n p) (right : RowShare T H' X.card q) (t : ℝ) :
    (holes F X D : ℝ) ≤ (1-t)^2*H+(X.card-q)*(t^2*T+c-(A ∪ X).card+m)+
      X.card*p+(X.card-q+(D.card:ℝ))*q := by
  obtain ⟨v,hv⟩ := row_weights_exist prices right fee
  have deg := weighted_degree hv.non hv.cliques hv.mass
  let b := c-(A ∪ X).card+m
  have pay (x) (hx : x ∈ X) :
      (lackIn F D x : ℝ) ≤ (1-t)^2*(cost F 4 x-c)+v x*(t^2*T+b-D.card)+
        (p+D.card)+v x*((X.filter (F.Adj x)).card:ℝ) := by
    have ln : ((A.filter (F.Adj x)).card:ℝ) ≤ n :=
      (Nat.cast_le.mpr (card_filter_le _ _)).trans len
    have pe := sub_nonneg.mpr (base x hx)
    have cap := demand_cap F dw size (base x hx)
    have lim : truncated F (A ∪ X) D x ≤ (((A ∪ X).filter (F.Adj x)).card:ℝ) :=
      min_le_left _ _
    rw [filter_union,card_union_of_disjoint
      (dis.mono (filter_subset _ _) (filter_subset _ _)),Nat.cast_add] at lim
    have width : (lackIn F D x : ℝ) ≤ D.card := Nat.cast_le.mpr (card_filter_le _ _)
    have reserve := (bill x hx).weighted left hm ln (hv.non x hx) (hv.top x hx) (hv.pay x hx)
    have loss := weighted_excess (T:=T) pe (hv.non x hx) (Or.imp_right
      (fun h => ⟨h.1,h.2.trans (sub_le_sub_left (low x hx) _)⟩) (hv.pay x hx)) t
    unfold b
    linarith only [mul_le_mul_of_nonneg_left cap (hv.non x hx),
      mul_le_mul_of_nonneg_left lim (hv.non x hx),
      mul_le_mul_of_nonneg_left width (sub_nonneg.mpr (hv.top x hx)),reserve,loss]
  have raw := sum_le_sum pay
  rw [← Nat.cast_sum,sum_add_distrib,sum_add_distrib,sum_add_distrib,
    ← mul_sum,← sum_mul,hv.mass,sum_const,nsmul_eq_mul] at raw
  unfold holes
  unfold b at raw
  unfold extraCost at part
  linarith only [raw,deg,mul_le_mul_of_nonneg_left part (sq_nonneg (1-t))]

end Erdos917
