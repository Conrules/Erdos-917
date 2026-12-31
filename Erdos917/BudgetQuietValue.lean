import Erdos917.BudgetWindow

/-!
# Arithmetic for separately counting the vertices with independent opposite neighborhoods
-/

namespace Erdos917.Budget
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} {G F : SimpleGraph V} {a b c x y p q : V}
    {A B U W S T P Q C : Finset V} {d r i j : ℕ} {f g : V → V}
    {k l m n s t w z v h : ℕ}

/-- The last three arguments count the two quiet sets and the missing pairs. -/
def QuietValue (d r i j k l m n v : ℕ) : Prop :=
  r * ((i-k)*(j-l)) + d*(k*n + l*m) ≤ d*(v + 2*k*l)

theorem QuietValue.flip (a : QuietValue d r i j k l m n v) :
    QuietValue d r j i l k n m v := by
  unfold QuietValue at *
  linarith only [a]

theorem QuietValue.of_free (rate : r ≤ d) (loss : m ≤ s + 2*k)
    (size : (i-k)*(j-l) + (k*n + l*s) ≤ v) :
    QuietValue d r i j k l m n v := by
  unfold QuietValue
  have e := Nat.mul_le_mul_left (d*l) loss
  have f := Nat.mul_le_mul_left d size
  have g := Nat.mul_le_mul_right ((i-k)*(j-l)) rate
  linarith only [e,f,g]

theorem QuietValue.single (a : QuietValue d r i j k l s t w)
    (floor : k ≤ i) (old : l ≤ j) (rate : r ≤ d)
    (left : m ≤ s+1) (right : n ≤ t)
    (pay : allowanceAt d r l j ≤ d*z) (eq : w+z = v) :
    QuietValue d r (i+1) j k l m n v := by
  unfold QuietValue at *
  rw [show i+1-k = i-k+1 by omega]
  rw [window_value rate old] at pay
  rw [← eq]
  linarith only [a,pay,Nat.mul_le_mul_left (d*l) left,Nat.mul_le_mul_left (d*k) right]

theorem QuietValue.batch (a : QuietValue d r (i-h) j s l t w v)
    (floor : k ≤ i) (count : s+h = k)
    (left : m ≤ t+(h+h)) (right : n ≤ w)
    (pay : h*n ≤ z) :
    QuietValue d r i j k l m n (v+z) := by
  unfold QuietValue at *
  rw [show i-h-s = i-k by omega] at a
  rw [← count] at a ⊢
  linarith only [a,Nat.mul_le_mul_left d pay,Nat.mul_le_mul_left (d*l) left,
    Nat.mul_le_mul_left (d*s) right]

end Erdos917.Budget
