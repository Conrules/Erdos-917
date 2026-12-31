import Erdos917.ProfileShore

/-!
# Paying for a decrease in both witness bounds
-/

namespace Erdos917.Profile
open Finset
open scoped Classical

open ColumnElim

variable {X Y : Type*} [Fintype X] [Fintype Y]
  {a q β w α D t J ε : ℝ} {N : Y → Finset X}
  {u : Y → ℝ} {seen : Y → Prop}

omit [Fintype Y] in
theorem drop_gain (N : Y → Finset X) (seen : Y → Prop)
    (t w : ℝ) (ep : 0 ≤ ε) (y : Y) :
    (if seen y then max (gain N t (w-ε) y) 0 else 0) ≤
      (if seen y then max (gain N t w y) 0 else 0) + ε*Fintype.card X := by
  have nonneg := mul_nonneg ep (Nat.cast_nonneg (α := ℝ) (Fintype.card X))
  by_cases h : seen y
  · rw [if_pos h,if_pos h]
    apply max_le
    · apply le_trans _ (add_le_add_left (le_max_left _ _) _)
      unfold gain
      linarith only [mul_nonneg ep (Nat.cast_nonneg (α := ℝ) (N y).card)]
    · exact add_nonneg (le_max_right _ _) nonneg
  · rw [if_neg h,if_neg h]
    exact le_add_of_nonneg_right nonneg

theorem drop_positive (c : Allows N seen w J D)
    (ha : 0 < Fintype.card X) (hb : Fintype.card Y ≤ Fintype.card X)
    (ww : w ≤ 1) (jj : J ≤ 2) (t0 : 0 ≤ t) (t1 : t ≤ 1) (ep : 0 ≤ ε) :
    (∑ y, if seen y then max (gain N t (w-ε) y) 0 else 0) ≤
      t^2*(J-ε)*(Fintype.card X:ℝ)^2 + (D+2*ε*(Fintype.card X:ℝ)^2) := by
  have orig := c.positive ha hb ww jj t0 t1
  have le := sum_le_sum (s := univ) fun y _ => drop_gain N seen t w ep y
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul] at le
  have size : (Fintype.card Y:ℝ) ≤ Fintype.card X := by exact_mod_cast hb
  have m := mul_le_mul_of_nonneg_right size
    (mul_nonneg ep (Nat.cast_nonneg (α := ℝ) (Fintype.card X)))
  have t2 := pow_le_pow_left₀ t0 t1 2
  have r := mul_le_mul_of_nonneg_right t2 (mul_nonneg ep (sq_nonneg (Fintype.card X:ℝ)))
  linarith only [orig,le,m,r]

theorem drop_benefit {A : Y → Prop} (c : Allows N A w J D)
    (aX : (Fintype.card X:ℝ) = a)
    (ha : 0 < a) (hb : Fintype.card Y ≤ Fintype.card X)
    (e : ∀ y, ((N y).card:ℝ) = a*(1-q*u y))
    (hq : 0 < q) (qh : q ≤ 1/2) (ww : w ≤ 1) (jj : J ≤ 2)
    (a0 : 1/20 ≤ α) (a1 : α ≤ 2) (ep : 0 ≤ ε) :
    a*q*(∑ y, tested A (fun i => benefit α q (w-ε) (u i)) y) ≤
      (α*q)^2*(J-ε)*a^2 + (D+2*ε*a^2) := by
  have ap : 0 ≤ α := by linarith only [a0]
  have low : 0 < Fintype.card X := by exact_mod_cast (aX.symm ▸ ha : (0:ℝ) < Fintype.card X)
  have hi : α*q ≤ 1 := by linarith only [mul_le_mul_of_nonneg_right a1 hq.le,qh]
  have h := drop_positive c low hb ww jj (mul_nonneg ap hq.le) hi ep
  rw [aX] at h
  apply le_of_eq_of_le _ h
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro y _
  rw [gain_formula aX ha hq α (w-ε) (e y)]
  by_cases hy : A y <;> simp [tested,hy]

end Erdos917.Profile
