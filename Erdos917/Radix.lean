import Erdos917.Mass

/-!
# Reading the signs of many small coefficients at once

A digit has width w+1. We add a bias of 2^w+r to every signed
coefficient. If the absolute value of every coefficient plus r is
less than 2^w there is no carry between digits. Testing the high
bits of the biased number now proves that every coefficient is at
least -r. This is a statement about integers, independent of the
choice of real variables in a later application.
-/

namespace Erdos917.Radix
open Finset

def base (w : ℕ) : ℕ := 2^(w+1)

theorem base_eq (w : ℕ) : base w = 2 * 2^w := by rw [base,pow_succ,mul_comm]

theorem base_pos (w : ℕ) : 0 < base w := by rw [base]; positivity

def pack (w n : ℕ) (f : ℕ → ℕ) : ℕ := ∑ i ∈ range n, f i * base w ^ i

def ones (w n : ℕ) : ℕ := (base w ^ n - 1) / (base w - 1)

theorem ones_eq (w n : ℕ) : ones w n = ∑ i ∈ range n, base w ^ i := by
  have one : 1 < base w := by
    rw [base_eq]
    have pos : 0 < 2^w := by positivity
    omega
  have eq : (base w - 1) * (∑ i ∈ range n, base w ^ i) + 1 = base w ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ,Nat.mul_add,Nat.sub_mul (base w) 1 (base w ^ n),Nat.one_mul,pow_succ']
      have le := Nat.mul_le_mul_right (base w ^ n) one.le
      rw [one_mul] at le
      omega
  rw [ones,← eq,Nat.add_sub_cancel,Nat.mul_div_cancel_left _ (by omega : 0 < base w-1)]

theorem pack_constant (w n a : ℕ) : pack w n (fun _ => a) = a * ones w n := by
  rw [pack,ones_eq,mul_sum]

theorem pack_step (w n : ℕ) (f : ℕ → ℕ) :
    pack w (n+1) f = f 0 + base w * pack w n (fun i => f (i+1)) := by
  rw [pack,pack,sum_range_succ',mul_sum,add_comm]
  simp only [pow_zero,mul_one,pow_succ']
  congr 1
  apply sum_congr rfl
  intro i _
  ring

theorem pack_bit {w n : ℕ} {f : ℕ → ℕ} (h : ∀ i < n, f i < base w)
    (i : ℕ) (hi : i < n) :
    (pack w n f).testBit (w + i * (w+1)) = (f i).testBit w := by
  induction n generalizing i f with
  | zero => omega
  | succ n ih =>
    rw [pack_step]
    have hf := h 0 (by omega)
    cases i with
    | zero =>
      have mod : (f 0 + base w * pack w n (fun j => f (j+1))) % 2^(w+1) = f 0 := by
        rw [← base,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hf]
      simpa [mod] using
        (Nat.testBit_mod_two_pow (f 0 + base w * pack w n (fun j => f (j+1))) (w+1) w).symm
    | succ i =>
      rw [Nat.succ_mul,← add_assoc,← Nat.testBit_div_two_pow,← base,
        Nat.add_mul_div_left _ _ (base_pos _),Nat.div_eq_of_lt hf,zero_add]
      exact ih (f := fun j => f (j+1)) (fun j hj => h _ (by omega)) i (by omega)

theorem digit_high {x w : ℕ} (lt : x < base w) : x.testBit w = true ↔ 2^w ≤ x := by
  have pos : 0 < 2^w := by positivity
  rw [base_eq] at lt
  have small : x / 2^w < 2 := (Nat.div_lt_iff_lt_mul pos).mpr lt
  rw [Nat.testBit_eq_decide_div_mod_eq,decide_eq_true_eq,Nat.mod_eq_of_lt small,
    show (2^w ≤ x) = (1 * 2^w ≤ x) by rw [one_mul], ← Nat.le_div_iff_mul_le pos]
  omega

theorem high_bits {w n z : ℕ} (mask : z &&& (2^w * ones w n) = 2^w * ones w n)
    {f : ℕ → ℕ} (lt : ∀ i < n, f i < base w) (eq : z = pack w n f) :
    ∀ i < n, 2^w ≤ f i := by
  intro i hi
  have small : 2^w < base w := by
    rw [base_eq]
    have : 0 < 2^w := by positivity
    omega
  have high := (digit_high small).mpr le_rfl
  have h := congrArg (fun m : ℕ => m.testBit (w + i * (w+1))) mask
  rw [← pack_constant,eq] at h
  change ((_ &&& _ : ℕ).testBit _) = _ at h
  rw [Nat.testBit_and,pack_bit lt i hi,pack_bit (f := fun _ => 2^w) (fun _ _ => small) i hi,
      high,Bool.and_true] at h
  exact (digit_high (lt i hi)).mp h

end Erdos917.Radix
