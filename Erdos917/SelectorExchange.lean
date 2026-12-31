import Erdos917.DrawAggregate

/-!
# Replacing one coordinate of a uniform sample by a fresh column
-/

namespace Erdos917.Selector
open Finset SimpleGraph
open scoped Classical

noncomputable section

variable {V I : Type*} [Fintype V] [Fintype I] {A N : V → Finset V}
  {R : V → V → Finset V} {k L : ℝ} {x y z : V} {a b c : I}

def exchange (a : I) (p : (I → V) × V) : (I → V) × V :=
  (Function.update p.1 a p.2,p.1 a)

omit [Fintype I] [Fintype V] in
theorem exchange_twice (a : I) : Function.Involutive (exchange (V:=V) a) := by
  rintro ⟨f,y⟩
  simp [exchange]

theorem refresh (g : V → V → V → ℝ) (ab : a ≠ b) (ac : a ≠ c) :
    (Fintype.card V:ℝ)*(∑ f : I → V, g (f a) (f b) (f c)) =
      ∑ f : I → V, ∑ y, g y (f b) (f c) := by
  let e := (exchange_twice (V:=V) a).toPerm
  let h (p : (I → V) × V) := g (p.1 a) (p.1 b) (p.1 c)
  have step := Equiv.sum_comp e h
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at step
  have eq (f : I → V) (y : V) : h (e (f,y)) = g y (f b) (f c) := by
    change h (exchange a (f,y)) = _
    simp [h,exchange,Function.update_of_ne ab.symm,Function.update_of_ne ac.symm]
  simp_rw [eq] at step
  rw [step]
  simp [h,mul_sum]

theorem average {g : V → V → V → ℝ} {D : ℝ} (n : 0 < Fintype.card V)
    (ab : a ≠ b) (ac : a ≠ c)
    (limit : ∀ u v, (∑ y, g y u v) ≤ (Fintype.card V:ℝ)*D) :
    (∑ f : I → V, g (f a) (f b) (f c)) ≤ (Fintype.card (I → V):ℝ)*D := by
  apply le_of_mul_le_mul_left _ (Nat.cast_pos (α:=ℝ) |>.mpr n)
  rw [refresh g ab ac]
  have sum := sum_le_sum (s:=univ) fun (f : I → V) _ => limit (f b) (f c)
  rw [sum_const,nsmul_eq_mul,card_univ] at sum
  exact sum.trans_eq (by ring)

end

end Erdos917.Selector
