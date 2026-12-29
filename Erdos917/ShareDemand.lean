import Erdos917.RowShare

/-!
# A truncated row needs only its remaining possible width
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] (F : SimpleGraph V) {A W X D : Finset V}
    {m c T U H n p q : ℝ}


/-- Missing pairs counted in a row after its unused baseline and
the matched positions have both been set aside. -/
theorem shared_demand (dis : Disjoint W D) (size : (W.card : ℝ) ≤ c)
    (floor : ∀ x ∈ X, c ≤ cost F 4 x)
    (bill : ∀ x ∈ X, RowPrice m (W.filter (F.Adj x)).card T (cost F 4 x-c) (U+H))
    (pos : 0 ≤ U) (part : extraCost F X c ≤ H) (hm : 0 ≤ m)
    (len : (D.card : ℝ) ≤ n)
    (left : RowShare T U n p) (right : RowShare T H X.card q) :
    (holes F X D : ℝ) ≤ H+(X.card-q)*(c-W.card+m) +
      X.card*p + (X.card+(D.card:ℝ))*q := by
  let b := c-W.card+m
  let w := max 0 ((D.card:ℝ)-b)
  let f (x) := max 0 ((lackIn F D x : ℝ) - (cost F 4 x-c) - b)
  have non : 0 ≤ H := le_trans (sum_nonneg fun x hx => sub_nonneg.mpr (floor x hx)) part
  have nw : 0 ≤ w := le_max_left _ _
  have sizew : w ≤ n := max_le ((Nat.cast_nonneg _).trans len)
    ((sub_le_self _ (add_nonneg (sub_nonneg.mpr size) hm)).trans len)
  have bound (x) (hx : x ∈ X) : (lackIn F D x : ℝ) - (cost F 4 x-c) - b ≤ w := by
    have fwd : (lackIn F D x : ℝ) ≤ D.card := Nat.cast_le.mpr (card_filter_le _ _)
    exact (sub_le_sub (le_trans (sub_le_self _ (sub_nonneg.mpr (floor x hx))) fwd)
      le_rfl).trans (le_max_right _ _)
  have cap : (∑ x ∈ X, f x) ≤ (X.card:ℝ)*w := by
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun x hx => max_le nw (bound x hx)
  have pay (x) (hx : x ∈ X) : T*f x ≤ (U+H)+w*(cost F 4 x-c) := by
    apply (bill x hx).cap (add_nonneg pos non) (sub_nonneg.mpr (floor x hx)) nw (bound x hx)
    have h := demand_cap F dis size (floor x hx)
    have e : truncated F W D x ≤ ((W.filter (F.Adj x)).card : ℝ) := min_le_left _ _
    unfold b
    linarith only [h,e]
  have total := sum_le_sum pay
  rw [← mul_sum,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul] at total
  have amt : T*(∑ x ∈ X, f x) ≤ X.card*U+(X.card+w)*H := by
    unfold extraCost at part
    linarith only [total,mul_le_mul_of_nonneg_left part nw]
  have lim := left.split_cost right nw (Nat.cast_nonneg _) sizew
    (le_add_of_nonneg_left (Nat.cast_nonneg _)) cap amt
  have row (x) (_ : x ∈ X) :
      (lackIn F D x : ℝ) ≤ f x + (cost F 4 x-c) + b := by
    have a := le_max_right 0 ((lackIn F D x : ℝ) - (cost F 4 x-c) - b)
    unfold f
    linarith only [a]
  have raw := sum_le_sum row
  rw [← Nat.cast_sum,sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul] at raw
  change (holes F X D : ℝ) ≤ _ + extraCost F X c + X.card*b at raw
  rcases le_total b (D.card:ℝ) with small|large
  · have eq : w = (D.card:ℝ)-b := max_eq_right (sub_nonneg.mpr small)
    rw [eq] at lim
    unfold b at lim raw
    linarith only [lim,raw,part]
  have mx : (holes F X D : ℝ) ≤ (X.card:ℝ)*D.card := by
    have exactSize := sum_le_sum (s := X) fun x _ =>
      (show lackIn F D x ≤ D.card from card_filter_le _ _)
    rw [sum_const,smul_eq_mul] at exactSize
    exact_mod_cast exactSize
  have dif := mul_le_mul_of_nonneg_left large (sub_nonneg.mpr right.cap)
  unfold b at dif
  linarith only [mx,dif,non,mul_nonneg (Nat.cast_nonneg (α := ℝ) X.card) left.non,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) X.card) right.non]

end Erdos917
