import Erdos917.NeighborRows

/-!
# The flow to a third shore after reserving only one slot per matched pair
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] (F : SimpleGraph V) {W X D : Finset V}
    {m c T U H k l : ℝ}

theorem saved_flow (dis : Disjoint W D) (size : (W.card : ℝ) ≤ c)
    (floor : ∀ x ∈ X, c ≤ cost F 4 x)
    (bill : ∀ x ∈ X, RowPrice m (W.filter (F.Adj x)).card T (cost F 4 x-c) U)
    (pos : 0 ≤ U) (part : extraCost F X c ≤ H) (hm : 0 ≤ m)
    (hk : 0 ≤ k) (hl : 0 ≤ l) :
    0 ≤ 4*k*l*(k*U+l*H+H+X.card*(c-W.card+m)-holes F X D) +
      (k*D.card+l*X.card-k*l*T)^2 := by
  let f (x) := max 0 (truncated F W D x-m)
  have bound (x) : truncated F W D x-m ≤ D.card :=
    (sub_le_self _ hm).trans (truncated_cap F W D x)
  have cap : (∑ x ∈ X, f x) ≤ (D.card:ℝ)*X.card := by
    rw [mul_comm,← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun x _ => max_le (Nat.cast_nonneg _) (bound x)
  have pay (x) (hx : x ∈ X) :
      T*f x ≤ U+D.card*(cost F 4 x-c) :=
    (bill x hx).cap pos (sub_nonneg.mpr (floor x hx)) (Nat.cast_nonneg _) (bound x)
      (sub_le_sub (min_le_left _ _) le_rfl)
  have total := sum_le_sum pay
  rw [← mul_sum,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul] at total
  have non : 0 ≤ H := le_trans (sum_nonneg fun x hx => sub_nonneg.mpr (floor x hx)) part
  have lim := RowPrice.tangent (Nat.cast_nonneg _) (Nat.cast_nonneg _) pos non cap
    (total.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left part (Nat.cast_nonneg _)))) hk hl
  have row (x) (hx : x ∈ X) :
      (lackIn F D x : ℝ) ≤ f x + (cost F 4 x-c) + (c-W.card+m) := by
    have a : truncated F W D x-m ≤ f x := le_max_right _ _
    linarith only [a,demand_cap F dis size (floor x hx)]
  have raw := sum_le_sum row
  rw [← Nat.cast_sum,sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul] at raw
  change (holes F X D : ℝ) ≤ _ + extraCost F X c + X.card*(c-W.card+m) at raw
  have goal := raw.trans (add_le_add (add_le_add le_rfl part) le_rfl)
  exact lim.trans (add_le_add (mul_le_mul_of_nonneg_left
    (by linarith only [goal]) (by positivity)) le_rfl)

end Erdos917
