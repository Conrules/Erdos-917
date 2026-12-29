import Erdos917.ShareDemand
import Erdos917.InsideArcs

/-!
# Control cross edges and edges within the rows with the same two variables
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] (F : SimpleGraph V) {A W X D : Finset V}
    {m c T U H n p q : ℝ}


omit [Fintype V] in
theorem shared_cross (e : V → ℝ) (hm : 0 ≤ m) (sz : m ≤ A.card)
    (len : (A.card : ℝ) ≤ n)
    (non : ∀ x ∈ X, 0 ≤ e x) (total : ∑ x ∈ X, e x ≤ H)
    (bill : ∀ x ∈ X, RowPrice m (A.filter (F.Adj x)).card T (e x) U)
    (pos : 0 ≤ U) (left : RowShare T U n p) (right : RowShare T H X.card q) :
    (∑ x ∈ X, ((A.filter (F.Adj x)).card : ℝ)) ≤ X.card*(m+p)+(A.card-m)*q := by
  let w : ℝ := A.card-m
  let f (x : V) := ((A.filter (F.Adj x)).card : ℝ)-m
  have pw : 0 ≤ w := sub_nonneg.mpr sz
  have bound (x : V) : f x ≤ w :=
    sub_le_sub (Nat.cast_le.mpr (card_filter_le _ _)) le_rfl
  have each (x) (hx : x ∈ X) : T*max 0 (f x) ≤ U+w*e x :=
    (bill x hx).cap pos (non x hx) pw (bound x) le_rfl
  have full : (∑ x ∈ X, max 0 (f x)) ≤ (X.card:ℝ)*w := by
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun x _ => max_le pw (bound x)
  have cost := sum_le_sum each
  rw [← mul_sum,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul] at cost
  have lim := left.split_cost right pw (Nat.cast_nonneg _) ((sub_le_self _ hm).trans len)
    le_rfl full (cost.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left total pw)))
  have orig := sum_le_sum (s:=X) fun x _ => le_max_right 0 (f x)
  unfold f at orig lim
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul] at orig
  unfold w at lim
  linarith only [orig,lim]

omit [Fintype V] in
theorem shared_self (e : V → ℝ) (non : ∀ x ∈ X, 0 ≤ e x)
    (total : ∑ x ∈ X, e x ≤ H)
    (bill : ∀ x ∈ X, RowPrice 0 (X.filter (F.Adj x)).card T (e x) H)
    (right : RowShare T H X.card q) :
    internalArcs F X ≤ 2*X.card*q := by
  have each (x) (_ : x ∈ X) : ((X.filter (F.Adj x)).card : ℝ) ≤ X.card :=
    Nat.cast_le.mpr (card_filter_le _ _)
  have cap := sum_le_sum each
  rw [internal_degree_sum,sum_const,nsmul_eq_mul] at cap
  apply right.self_cost (Nat.cast_nonneg _) cap
  have pos := (sum_nonneg non).trans total
  have pay (x) (hx : x ∈ X) :
      T*((X.filter (F.Adj x)).card : ℝ) ≤ H+X.card*e x := by
    have h := (bill x hx).cap pos (non x hx) (Nat.cast_nonneg _) (each x hx)
      (by rw [sub_zero])
    rwa [max_eq_right (Nat.cast_nonneg _)] at h
  have sum := sum_le_sum pay
  rw [← mul_sum,internal_degree_sum,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul] at sum
  linarith only [sum,mul_le_mul_of_nonneg_left total (Nat.cast_nonneg (α:=ℝ) X.card)]

end Erdos917
