import Erdos917.BudgetQuietValue

/-!
# Eliminating two unobserved counts by square inequalities
-/

namespace Erdos917.Budget
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} {G F : SimpleGraph V} {a b c x y p q : V}
    {A B U W S T P Q C : Finset V} {d r i j : ℕ} {f g : V → V}

variable {k l m n t s L R Z : ℕ}

theorem four_le_square (x y : ℕ) : 4*x*y ≤ (x+y)^2 := by
  zify
  linarith only [sq_nonneg ((x : ℤ) - (y : ℤ))]

theorem active_tangent (u v l : ℕ) (cost : t*t ≤ L+t*k+m) :
    4*u*v*l*t ≤ 4*u^2*(L+m) + (v*l+u*k)^2 := by
  have main := four_le_square (2*u*t) (v*l+u*k)
  have sq := Nat.mul_le_mul_left (4*u^2) cost
  have cross : 2*(2*u*t)*(v*l+u*k) ≤ (2*u*t)^2 + (v*l+u*k)^2 := by
    linarith only [main]
  linarith only [cross,sq]

theorem quiet_eliminate {p q : ℕ} (u v : ℕ)
    (bill : QuietValue 1 1 i j k l p q Z)
    (pa : t+p = m) (pb : s+q = n)
    (ca : t*t ≤ L+t*k+m) (cb : s*s ≤ R+s*l+n) :
    4*u*v*((i-k)*(j-l)+k*n+l*m) ≤
      4*u*v*(Z+2*k*l) + 4*u^2*(L+R+m+n) + (v*l+u*k)^2 + (v*k+u*l)^2 := by
  have a := active_tangent u v l ca
  have b := active_tangent u v k cb
  unfold QuietValue at bill
  simp only [one_mul] at bill
  simp only [←pa,←pb] at a b ⊢
  linarith only [a,b,Nat.mul_le_mul_left (4*u*v) bill]

end Erdos917.Budget
