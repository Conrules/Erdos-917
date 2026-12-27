import Erdos917.TriangleGap

/-!
# Charging both endpoints of edges across a rectangle

An edge requires total excess at least t. Two independent prices
on the endpoint sets turn this into a family of homogeneous
quadratic constraints, including for t nonpositive and empty sets.
-/

namespace Erdos917

theorem edge_minimum {X Y T M D : ℝ} (hx : 0 ≤ X) (hd : 0 ≤ D) (hm : 0 ≤ M)
    (pay : T*(X*Y-M) ≤ X*D) : X*Y ≤ M+D ∨ T*Y ≤ M+D := by
  rcases hx.eq_or_lt with rfl | pos
  · exact Or.inl (by linarith only [hd,hm])
  rcases le_total T X with small | large
  · right
    apply le_of_mul_le_mul_left _ pos
    linarith only [pay,mul_nonneg (sub_nonneg.mpr small) hm]
  left
  rcases le_total (X*Y) M with few | enough
  · exact few.trans (le_add_of_nonneg_right hd)
  apply le_of_mul_le_mul_left _ pos
  linarith only [pay,mul_le_mul_of_nonneg_right large (sub_nonneg.mpr enough)]

theorem priced_rectangle {X Y t M D H k l : ℝ} (hx : 0 ≤ X) (hy : 0 ≤ Y)
    (hd : 0 ≤ D) (hh : 0 ≤ H) (hk : 0 ≤ k) (hl : 0 ≤ l) (hm : 0 ≤ M)
    (pay : t*(X*Y-M) ≤ Y*D+X*H) :
    0 ≤ 4*k*l*(M+k*D+l*H-X*Y) + (k*X+l*Y-k*l*t)^2 := by
  have hn : 0 ≤ k*D+l*H := by positivity
  have price : 0 ≤ 4*k*l := by positivity
  have full (h : X*Y ≤ M+(k*D+l*H)) :
      0 ≤ 4*k*l*(M+k*D+l*H-X*Y) + (k*X+l*Y-k*l*t)^2 :=
    add_nonneg (mul_nonneg price (by linarith only [h])) (sq_nonneg _)
  rcases le_total (l*Y) (k*X) with first | second
  · have h : l*t*(X*Y-M) ≤ X*(k*D+l*H) := by
      linarith only [mul_le_mul_of_nonneg_left pay hl,mul_le_mul_of_nonneg_right first hd]
    rcases edge_minimum hx hn hm h with yes | bound
    · exact full yes
    linarith only [mul_le_mul_of_nonneg_left bound price,sq_nonneg (k*X-l*Y-k*l*t)]
  have h : k*t*(Y*X-M) ≤ Y*(k*D+l*H) := by
    linarith only [mul_le_mul_of_nonneg_left pay hk,mul_le_mul_of_nonneg_right second hh]
  rcases edge_minimum hy hn hm h with yes | bound
  · exact full (by rwa [mul_comm X Y])
  linarith only [mul_le_mul_of_nonneg_left bound price,sq_nonneg (k*X-l*Y+k*l*t)]

open Finset SimpleGraph
open scoped Classical

variable {V : Type*} {F : SimpleGraph V} {A B : Finset V}

theorem holes_edge_price (F : SimpleGraph V) (A B : Finset V)
    (f g : V → ℝ) (t : ℝ) (hf : ∀ x ∈ A, 0 ≤ f x) (hg : ∀ y ∈ B, 0 ≤ g y)
    (pay : ∀ x ∈ A, ∀ y ∈ B, F.Adj x y → t ≤ f x + g y) :
    t*((A.card : ℝ)*B.card-holes F A B) ≤ B.card*(∑ x ∈ A, f x)+A.card*(∑ y ∈ B, g y) := by
  have row (x : V) (hx : x ∈ A) :
      t*((B.card : ℝ) - lackIn F B x) ≤ B.card*f x + ∑ y ∈ B, g y := by
    have term (y : V) (hy : y ∈ B) :
        t - (if ¬F.Adj x y then t else 0) ≤ f x + g y := by
      split
      · rw [sub_self]
        exact add_nonneg (hf x hx) (hg y hy)
      rw [sub_zero]
      exact pay x hx y hy (by tauto)
    have q := sum_le_sum term
    rw [sum_sub_distrib,sum_const,← sum_filter,sum_const,sum_add_distrib,sum_const,
      nsmul_eq_mul,nsmul_eq_mul,nsmul_eq_mul] at q
    unfold lackIn
    linarith only [q]
  have q := sum_le_sum row
  rw [← mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul,sum_add_distrib,← mul_sum,
    sum_const,nsmul_eq_mul] at q
  simpa only [holes,Nat.cast_sum] using q

end Erdos917