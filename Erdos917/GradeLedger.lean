import Erdos917.GradeSelect

/-!
# Summing the weighted bound over all witnesses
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

/-- Error charge. The first term comes from short traces. The
second term comes from the fixed linear space for each witness. -/
def charges (l h m x j f : ℕ) : ℕ :=
  (h-1) * (l * (l*l * (x*(2*h*m)))) + (h*(l*l)*f + j*(h*l*x))

theorem graded_total (C : ∀ y, Chain l (a y) (N y))
    (p : PrivateBound (fun j => (Q j : Set Y)) m)
    (cert : ∀ y, ∀ x ∈ M y, ∃ j, y ∈ Q j ∧ Isolate (Q j) N a (b j) y x)
    (hh : 1 ≤ h) (hl : 1 ≤ l) :
    (h-1) * (∑ i ∈ range l, price l i * volume univ (bands C i) M) ≤
      charges l h m (Fintype.card X) (Fintype.card J) (∑ j, finrank ℚ (errorSpace (b j))) := by
  let v := fun i j => volume (Q j) (bands C i) (selectMarks C Q M b h j)
  have all (i : ℕ) :
      price l i * volume univ (bands C i) M ≤
        l*l*(Fintype.card X * (2*h*m)) + ∑ j, price l i * v i j := by
    rw [← Finset.mul_sum]
    apply (Nat.mul_le_mul_left _ (select_cover C p cert h i)).trans
    rw [Nat.mul_add]
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (price_cap _ _)) _
  have t := sum_le_sum (s := range l) (fun i _ => all i)
  rw [sum_add_distrib, sum_const, smul_eq_mul, card_range, sum_comm] at t
  apply (Nat.mul_le_mul_left (h-1) t).trans
  rw [Nat.mul_add (h-1), Finset.mul_sum]
  have total := sum_le_sum (s := univ) (fun j _ => select_price C Q M b hh hl j)
  rw [sum_add_distrib, ← Finset.mul_sum _ _ (h*(l*l)), sum_const, smul_eq_mul, card_univ] at total
  exact Nat.add_le_add_left total _


end Erdos917.ColumnElim
