import Erdos917.Product
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Removing the unit shift

The finite factor is at least `d / (d+1)` times the desired contribution
when each row has `d` slots. An Archimedean argument then takes care of
the two factors simultaneously.
-/

namespace Erdos917

/-- Contribution of a shore with `a` vertices and `l` witness rows.
For an empty shore the contribution is zero. -/
noncomputable def capacity (a l : ℕ) : ℝ := (a : ℝ) ^ 2 / ((a : ℝ) + l)

theorem capacity_nonneg (a l : ℕ) : 0 ≤ capacity a l := by
  unfold capacity
  positivity

theorem capacity_le (a l : ℕ) : capacity a l ≤ a := by
  by_cases h : a = 0
  · simp [h,capacity]
  unfold capacity
  rw [div_le_iff₀ (by positivity)]
  nlinarith [show (0 : ℝ) ≤ (a : ℝ) * l by positivity]

theorem shift_bound (a l d : ℕ) :
    (d : ℝ) * capacity a l ≤ ((d : ℝ) + 1) * factor a l d := by
  by_cases h : a = 0
  · simp [h,capacity,factor]
  unfold capacity factor
  field_simp
  nlinarith [show (0 : ℝ) ≤ (a : ℝ) ^ 2 * d * l by positivity]

private theorem remove_square_shift {p q : ℝ} (hq : 0 ≤ q) {k : ℕ} (hk : 0 < k)
    (h : ∀ n : ℕ, 0 < n →
      ((n : ℝ) * k) ^ 2 * p ≤ ((n : ℝ) * k + 1) ^ 2 * q) : p ≤ q := by
  by_contra! hgap
  have hd : 0 < p - q := sub_pos.mpr hgap
  obtain ⟨n, hn⟩ := exists_nat_gt (3 * q / (p - q))
  have hn' : 0 < n := by
    have nz : (0 : ℝ) < n := lt_of_le_of_lt (by positivity) hn
    exact_mod_cast nz
  let d : ℝ := (n : ℝ) * k
  have d1 : 1 ≤ d := by
    unfold d
    exact_mod_cast (show 1 ≤ n * k from Nat.mul_pos hn' hk)
  have nd : (n : ℝ) ≤ d := by
    unfold d
    exact_mod_cast Nat.le_mul_of_pos_right n hk
  have strong : 3 * q < d * (p - q) := (div_lt_iff₀ hd).mp (hn.trans_le nd)
  have hmain : d ^ 2 * p ≤ (d + 1) ^ 2 * q := h n hn'
  nlinarith only [hmain, mul_lt_mul_of_pos_left strong (by linarith : 0 < d),
    mul_le_mul_of_nonneg_right d1 hq]

/-- A uniform bound for all positive replication factors implies the
unshifted product inequality. -/
theorem removeShift {a b l r k : ℕ} {q : ℝ} (hk : 0 < k)
    (h : ∀ n : ℕ, 0 < n → factor a l (n*k) * factor b r (n*k) ≤ q) :
    capacity a l * capacity b r ≤ q := by
  have hq := (mul_nonneg (factor_nonneg _ _ _) (factor_nonneg _ _ _)).trans (h 1 (by decide))
  apply remove_square_shift hq hk
  intro n hn
  let d := n * k
  have both := mul_le_mul (shift_bound a l d) (shift_bound b r d)
    (mul_nonneg (Nat.cast_nonneg _) (capacity_nonneg _ _))
    (mul_nonneg (by positivity) (factor_nonneg _ _ _))
  calc
    _ = ((d : ℝ) * capacity a l) * ((d : ℝ) * capacity b r) := by
      simp only [d,Nat.cast_mul]
      ring
    _ ≤ _ := both
    _ = ((n : ℝ) * k + 1) ^ 2 * (factor a l d * factor b r d) := by
      rw [← Nat.cast_mul]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (h n hn) (sq_nonneg _)

end Erdos917
