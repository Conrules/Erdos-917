import Erdos917.Radix

/-!
# A bound for the error of a packed sum

A code stores a difference of two natural numbers and an upper
bound for the magnitude of every coefficient. The high-bit test
gives a lower bound for a linear combination of bounded quantities.
-/

namespace Erdos917.Radix
open Finset

structure Code where
  pos : ℕ
  neg : ℕ
  size : ℕ

namespace Code

def value (p : Code) : ℤ := (p.pos : ℤ) - p.neg

def check (p : Code) (w n r : ℕ) : Bool :=
  let m := 2^w
  let bias := (m+r)*ones w n
  let mask := m * ones w n
  decide (p.size+r < m) && (((p.pos+bias-p.neg) &&& mask) == mask)

theorem check_lower {p : Code} {w n r : ℕ} (ok : p.check w n r = true)
    {f : ℕ → ℤ} (bound : ∀ i < n, (f i).natAbs ≤ p.size)
    (eq : p.value = ∑ i ∈ range n, f i * (base w : ℤ) ^ i) :
    ∀ i < n, -(r : ℤ) ≤ f i := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ok
  let m : ℕ := 2^w
  have small : p.size+r < m := ok.1
  let g (i : ℕ) := ((m : ℤ)+r+f i).toNat
  have nonnegative (i : ℕ) (hi : i < n) : 0 ≤ (m : ℤ)+r+f i := by
    have := bound i hi
    omega
  have digit (i : ℕ) (hi : i < n) : g i < base w := by
    have := bound i hi
    rw [base_eq]
    change g i < 2*m
    unfold g
    omega
  have total : (pack w n g : ℤ) = ((m+r)*ones w n : ℕ) + p.value := by
    rw [← pack_constant,eq,pack,pack]
    push_cast
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    unfold g
    rw [Int.toNat_of_nonneg (nonnegative i (mem_range.mp hi)),add_mul]
  unfold value at total
  have e : p.pos + (m+r)*ones w n - p.neg = pack w n g := by omega
  have high := high_bits ok.2 digit e
  intro i hi
  have h : m ≤ g i := high i hi
  have pm : 0 < m := by unfold m; positivity
  unfold g at h
  omega

theorem check_sum {p : Code} {w n r : ℕ} (ok : p.check w n r = true)
    {f : ℕ → ℤ} (bound : ∀ i < n, (f i).natAbs ≤ p.size)
    (eq : p.value = ∑ i ∈ range n, f i * (base w : ℤ) ^ i)
    {B : ℝ} {y : ℕ → ℝ} (hy : ∀ i < n, 0 ≤ y i ∧ y i ≤ B) :
    -((n*r : ℕ) : ℝ)*B ≤ ∑ i ∈ range n, (f i : ℝ) * y i := by
  have lo := check_lower ok bound eq
  have unit : ∀ i ∈ range n, -(r : ℝ)*B ≤ (f i : ℝ)*y i := by
    intro i hi
    have mem := mem_range.mp hi
    have lift : -(r : ℝ) ≤ (f i : ℝ) := by exact_mod_cast lo i mem
    exact (mul_le_mul_of_nonpos_left (hy i mem).2 (neg_nonpos.mpr (Nat.cast_nonneg r))).trans
      (mul_le_mul_of_nonneg_right lift (hy i mem).1)
  refine le_trans ?_ (sum_le_sum unit)
  rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_mul]
  exact le_of_eq (by ring)

end Code
end Erdos917.Radix
