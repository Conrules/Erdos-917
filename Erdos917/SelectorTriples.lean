import Erdos917.SelectorTrim

/-!
# Counting conflicts on the third side of a pair of incident edges
-/

namespace Erdos917.Selector
open Finset SimpleGraph
open scoped Classical

noncomputable section

variable {V : Type*} [Fintype V] {A N : V → Finset V} {R : V → V → Finset V}
  {k L : ℝ} {x y z : V}

def trip (A : V → Finset V) (R : V → V → Finset V) (y u v : V) : ℝ :=
  ∑ z, ∑ x ∈ link A R u z, ∑ w ∈ link A R v z, if w ∈ link A R y x then 1 else 0

theorem fixed_pair (A : V → Finset V) (hk : 1 ≤ k)
    (size : ∀ x z, ((R x z).card:ℝ) ≤ k) (x w : V) :
    (∑ y, if w ∈ link A R y x then (1:ℝ) else 0) ≤
      k + if w = x then (Fintype.card V:ℝ) else 0 := by
  rw [sum_boole]
  split
  · have e := Nat.cast_le (α:=ℝ) |>.mpr
      (card_le_univ (univ.filter (fun y => w ∈ link A R y x)))
    linarith only [hk,e]
  next ne =>
    rw [add_zero]
    refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (size x w)
    intro y hy
    exact (mem_link.mp (mem_filter.mp hy).2).2.2.resolve_left (Ne.symm ne)

theorem fixed_row (A : V → Finset V) (hk : 1 ≤ k)
    (size : ∀ x z, ((R x z).card:ℝ) ≤ k) (x : V) (W : Finset V) :
    (∑ w ∈ W, ∑ y, if w ∈ link A R y x then (1:ℝ) else 0) ≤
      (W.card:ℝ)*k + (Fintype.card V:ℝ) := by
  have step := sum_le_sum (s:=W) fun w _ => fixed_pair A hk size x w
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,sum_ite_eq'] at step
  refine step.trans (add_le_add le_rfl ?_)
  split <;> simp

theorem fixed_center (A : V → Finset V) (hk : 1 ≤ k)
    (size : ∀ x z, ((R x z).card:ℝ) ≤ k) (hL : 1 ≤ L)
    (sparse : ∀ y x, ((link A R y x).card:ℝ) ≤ 2*L*k)
    (scale : (Fintype.card V:ℝ) ≤ k^2) (u v z : V) :
    (∑ y, ∑ x ∈ link A R u z, ∑ w ∈ link A R v z,
      if w ∈ link A R y x then (1:ℝ) else 0) ≤ 6*L^2*k^3 := by
  have kp : 0 < k := by linarith only [hk]
  rw [sum_comm]
  have one (x : V) (_ : x ∈ link A R u z) :
      (∑ y, ∑ w ∈ link A R v z, if w ∈ link A R y x then (1:ℝ) else 0) ≤ 3*L*k^2 := by
    rw [sum_comm]
    refine (fixed_row A hk size x _).trans ?_
    linarith only [mul_le_mul_of_nonneg_right (sparse v z) kp.le,
      scale,mul_le_mul_of_nonneg_right hL (sq_nonneg k)]
  have total := sum_le_sum one
  rw [sum_const,nsmul_eq_mul] at total
  refine total.trans ?_
  have lp : 0 < L := by linarith only [hL]
  exact (mul_le_mul_of_nonneg_right (sparse u z) (by positivity : 0 ≤ 3*L*k^2)).trans_eq
    (by ring)

theorem trip_bound (A : V → Finset V) (hk : 1 ≤ k)
    (size : ∀ x z, ((R x z).card:ℝ) ≤ k) (hL : 1 ≤ L)
    (sparse : ∀ y x, ((link A R y x).card:ℝ) ≤ 2*L*k)
    (scale : (Fintype.card V:ℝ) ≤ k^2) (u v : V) :
    (∑ y, trip A R y u v) ≤ (Fintype.card V:ℝ)*(6*L^2*k^3) := by
  unfold trip
  rw [sum_comm]
  have h := sum_le_sum (s:=univ) fun z _ => fixed_center A hk size hL sparse scale u v z
  rwa [sum_const,nsmul_eq_mul,card_univ] at h

end

end Erdos917.Selector
