import Erdos917.DrawAggregate

/-!
# A finite obstruction to high target density
-/

namespace Erdos917.Draw
open Finset SimpleGraph
open scoped Classical

variable {V I : Type*} [Fintype V] [Fintype I] {N : V → Finset V}
  {R : V → V → Finset V} {k : ℝ} {m C d : ℝ}


theorem absorb {r L T J K w : ℝ} (c : 0 < C) (j : 0 ≤ J) (b : 0 ≤ K)
    (a : r*J ≤ T) (e : r^2*K ≤ T)
    (one : 64*m*k ≤ C*r) (two : 32*L*m*k^2 ≤ r^2)
    (h : C*T ≤ 16*C*m^2*w + 16*m*k*J + 8*C*L*m*k^2*K) :
    T ≤ 32*m^2*w := by
  apply le_of_mul_le_mul_left _ c
  linarith only [h,mul_le_mul_of_nonneg_right one j,
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right two b) c.le,
    mul_le_mul_of_nonneg_left a c.le,mul_le_mul_of_nonneg_left e c.le]

/-- The hypotheses involve only density, size and local selection bounds. -/
structure Window (n d m k C : ℝ) (t : ℕ) : Prop where
  density : 0 < d
  left : 0 < m
  scale : 0 < C
  choices : 4*Real.exp (4*C) ≤ t
  volume : 32*m^2 < n^2*(d^2)^t
  product : 64*m*k ≤ C*(d^2*n)
  overlap : 32*Real.exp (4*C)*m*k^2 ≤ (d^2*n)^2

theorem window_time {n : ℝ} {t : ℕ} (h : Window n d m k C t) : 2 ≤ t := by
  have t' := h.choices
  have one : 1 ≤ Real.exp (4*C) := by
    rw [← Real.exp_zero,Real.exp_le_exp]
    linarith [h.scale]
  have : (2:ℝ) ≤ t := by linarith
  exact_mod_cast this

theorem obstruction {t : ℕ} (n : 0 < Fintype.card V)
    (w : Window (Fintype.card V) d m k C t)
    (off : ∀ x, R x x = ∅) (size : ∀ x z, ((R x z).card:ℝ) ≤ k)
    (small : Capacity N R (Fin t) m) : length N < d*(Fintype.card V:ℝ)^2 := by
  by_contra! big
  have two := window_time w
  have nn : ∀ z ∈ univ, 0 ≤ co N z := fun _ _ => Nat.cast_nonneg _
  have np : 0 < (Fintype.card V:ℝ) := Nat.cast_pos.mpr n
  have hr : 0 ≤ d^2*(Fintype.card V:ℝ) := by positivity
  have L := initial w.density.le big
  have low := moments hr nn L t
  have first := successive hr nn L t 1 (by omega)
  have second := successive hr nn L t 2 two
  rw [pow_one] at first
  have q (j : ℕ) : 0 ≤ moment N j := sum_nonneg fun _ _ => pow_nonneg (Nat.cast_nonneg _) _
  have h := absorb w.scale (q (t-1)) (q (t-2)) first second w.product w.overlap
    (aggregate w.scale w.left w.choices off size small)
  rw [card_univ,Fintype.card_prod,Nat.cast_mul,mul_pow] at low
  have l := mul_lt_mul_of_pos_right w.volume (pow_pos np t)
  linarith only [h,l,low]

end Erdos917.Draw
