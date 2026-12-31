import Erdos917.GradePrice

/-!
# Cauchy–Schwarz with the reciprocal rank weights
-/

namespace Erdos917.ColumnElim
open Finset Module Submodule
open scoped Classical



theorem price_pair {l i : ℕ} (hi : i < l) (v : ℕ) :
    (l*v)^2 ≤ ((i+1)*v) * (price l i * v + (l+1)*v) := by
  rw [← Nat.add_mul, mul_pow, pow_two l, pow_two v]
  have b := Nat.mul_le_mul_right (v*v) (price_lower hi)
  simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using b

theorem price_cauchy (l : ℕ) (v : ℕ → ℕ) :
    (l * ∑ i ∈ range l, v i)^2 ≤
      (∑ i ∈ range l, (i+1)*v i) *
      ((∑ i ∈ range l, price l i*v i) + (l+1) * ∑ i ∈ range l, v i) := by
  rw [Finset.mul_sum, Finset.mul_sum, ← sum_add_distrib]
  exact sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun _ _ => Nat.zero_le _)
    (fun _ _ => Nat.zero_le _) (fun i hi => price_pair (mem_range.mp hi) _)

theorem price_combine (l h : ℕ) (v : ℕ → ℕ) {d w : ℕ}
    (bill : (∑ i ∈ range l, (i+1)*v i) ≤ d)
    (cost : (h-1)*(∑ i ∈ range l, price l i*v i) ≤ w) :
    (h-1)*(l * ∑ i ∈ range l, v i)^2 ≤
      d * (w + (h-1)*((l+1) * ∑ i ∈ range l, v i)) := by
  apply (Nat.mul_le_mul_left _ (price_cauchy l v)).trans
  rw [Nat.mul_left_comm, Nat.mul_add (h-1)]
  exact Nat.mul_le_mul bill (Nat.add_le_add_right cost _)


end Erdos917.ColumnElim
