import Erdos917.TollCover

/-!
# Weighting the rank cost of a witness by its price
-/

namespace Erdos917.ColumnElim
open Finset Module Submodule
open scoped Classical

variable {X Y J D : Type*}
  [AddCommGroup D] [Module ℚ D] [FiniteDimensional ℚ D]
  [Fintype X] [Fintype Y] [Fintype J]
  {l h m : ℕ} {Q : J → Finset Y} {A : J → Y → Finset X}
  {N M : Y → Finset X} {a : Y → X → D} {C : ∀ y, Chain l (a y) (N y)}
  {F : Type*} [AddCommGroup F] [Module ℚ F] [FiniteDimensional ℚ F]
  {b : J → Y → X → F}
  {B : ℕ} {v w : Y → X → ℕ} {z : J → ℕ} {u : Y → ℕ}

/-- Charges applicable to each witness separately. -/
noncomputable def tollBudget (l h m B : ℕ) (z : J → ℕ) (b : J → Y → X → F) :=
  (h-1) * (l * (l*l * (B * (Fintype.card X * (2*h*m))))) +
    ∑ j, z j * (h*(l*l)*finrank ℚ (errorSpace (b j)) + h*l*Fintype.card X)

theorem toll_total (C : ∀ y, Chain l (a y) (N y))
    (p : PrivateBound (fun j => (Q j : Set Y)) m)
    (cap : ∀ y x, v y x ≤ B)
    (cert : ∀ y, ∀ x ∈ N y, ∃ j, y ∈ Q j ∧ v y x ≤ z j ∧
      Isolate (Q j) N a (b j) y x)
    (hh : 1 ≤ h) (hl : 1 ≤ l) :
    (h-1) * (∑ i ∈ range l, price l i * ∑ y, ∑ x ∈ bands C i y, v y x) ≤
      tollBudget l h m B z b := by
  let V := fun i j => volume (Q j) (bands C i) (selectMarks C Q N b h j)
  have all (i : ℕ) :
      price l i * (∑ y, ∑ x ∈ bands C i y, v y x) ≤
        l*l*(B*(Fintype.card X * (2*h*m))) + ∑ j, z j * (price l i * V i j) := by
    apply (Nat.mul_le_mul_left _ (toll_cover C p cap cert h i)).trans
    rw [Nat.mul_add, Finset.mul_sum]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (price_cap _ _))
      (sum_le_sum fun j _ => (Nat.mul_left_comm _ _ _).le)
  have t := sum_le_sum (s := range l) (fun i _ => all i)
  rw [sum_add_distrib, sum_const, smul_eq_mul, card_range, sum_comm] at t
  apply (Nat.mul_le_mul_left (h-1) t).trans
  rw [Nat.mul_add (h-1), Finset.mul_sum]
  apply Nat.add_le_add_left
  apply sum_le_sum
  intro j _
  rw [← Finset.mul_sum, Nat.mul_left_comm]
  exact Nat.mul_le_mul_left _ (select_price C Q N b hh hl j)


end Erdos917.ColumnElim
