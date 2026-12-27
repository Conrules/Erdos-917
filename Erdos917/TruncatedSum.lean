import Erdos917.CappedFlow

/-!
# A bound for missing pairs from the smaller class
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] (F : SimpleGraph V) {W X D : Finset V}
    {c T U H k h : ℝ}

theorem truncated_sum (sub : X ⊆ W) (floor : ∀ x ∈ W, c ≤ cost F 4 x)
    (pay : ∀ x ∈ W, ∀ y ∈ W, F.Adj x y → T ≤ cost F 4 x-c+(cost F 4 y-c))
    (money : extraCost F W c ≤ U) (D : Finset V) :
    T*(∑ x ∈ X, truncated F W D x) ≤ ((X.card : ℝ)+D.card)*U := by
  have bill : extraCost F X c ≤ U := le_trans
    (sum_le_sum_of_subset_of_nonneg sub fun y hy _ => sub_nonneg.mpr (floor y hy)) money
  have total := sum_le_sum (s := X) fun x hx => truncated_price F D floor pay (sub hx)
  rw [← mul_sum,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul] at total
  change T*_ ≤ D.card*extraCost F X c + X.card*extraCost F W c at total
  linarith only [total,mul_le_mul_of_nonneg_left bill (Nat.cast_nonneg (α := ℝ) D.card),
    mul_le_mul_of_nonneg_left money (Nat.cast_nonneg (α := ℝ) X.card)]

theorem truncated_tangent (sub : X ⊆ W) (dis : Disjoint W D) (size : (W.card : ℝ) ≤ c)
    (floor : ∀ x ∈ W, c ≤ cost F 4 x)
    (pay : ∀ x ∈ W, ∀ y ∈ W, F.Adj x y → T ≤ cost F 4 x-c+(cost F 4 y-c))
    (money : extraCost F W c ≤ U) (part : extraCost F X c ≤ H) (hk : 0 ≤ k) (hh : 0 ≤ h) :
    0 ≤ 4*h*(2*k*U+H+X.card*(c-W.card)-holes F X D)+
      ((1+h)*(((X.card : ℝ)+D.card)/2)-k*h*T)^2 := by
  let r := ((X.card : ℝ)+D.card)/2
  have J : (∑ x ∈ X, truncated F W D x) ≤ r*r := by
    have each := sum_le_sum (s := X) fun x _ => truncated_cap F W D x
    rw [sum_const,nsmul_eq_mul] at each
    unfold r
    linarith only [each,sq_nonneg ((X.card : ℝ)-D.card)]
  have non : 0 ≤ U := le_trans (sum_nonneg fun x hx => sub_nonneg.mpr (floor x hx)) money
  have mul : T*(∑ x ∈ X, truncated F W D x) ≤ 2*r*U := by
    unfold r
    linarith only [truncated_sum F sub floor pay money D]
  have bound := internal_tangent (show 0 ≤ r by unfold r; positivity) non J mul hk hh
  have raw := sum_le_sum (s := X) fun x hx => demand_cap F dis size (floor x (sub hx))
  rw [← Nat.cast_sum,sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul] at raw
  change (holes F X D : ℝ) ≤ _ + extraCost F X c + X.card*(c-W.card) at raw
  have right := raw.trans (add_le_add (add_le_add le_rfl part) le_rfl)
  apply bound.trans
  exact add_le_add (mul_le_mul_of_nonneg_left (by linarith only [right]) (by positivity)) le_rfl

end Erdos917