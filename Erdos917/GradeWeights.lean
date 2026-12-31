import Erdos917.GradeKeptSum
import Erdos917.GradeCosts

/-!
# A weighted missing-pair inequality for bridge certificates
-/

namespace Erdos917.ColumnElim
open Finset Module Submodule
open scoped Classical

variable {X Y I J : Type*} {P : I → Finset X} {Q : J → Finset Y}
  {N M : Y → Finset X} {k H t m n l h v : ℕ} {r : X → ℕ} {u w : Y → ℕ}
  [Fintype X] [Fintype Y] [Fintype I]
  {R : ∀ i, Slots (P i) r H k}
  [Fintype J]

/-- Both sets of weights are arbitrary subject to the displayed
supporting inequalities. Distinct witnesses may have different fees. -/
theorem weighted_missing (lim : ∀ x, r x ≤ H)
    {D : I → ℕ} (fee : ∀ i, ∀ x ∈ P i, r x * missedWeight N u x ≤ D i)
    (cert : ∀ y, ∀ x ∈ M y, ∃ i j L Z, Cut N (P i) (Q j) y x L Z)
    (p : PrivateBound (fun i => (P i : Set X)) n)
    (q : PrivateBound (fun j => (Q j : Set Y)) m)
    (hh : 1 ≤ h) (hl : 1 ≤ l) (k : ℕ)
    (slope : ∀ y, w y + (u y)^2 + v^2*(l+1) ≤ 2*u y*v*l) :
    (h-1) * ((k-1) * mass M r w) ≤
      (h-1) * (H*((k-1)*(2*k*n)*(∑ y, w y))) +
      k * ((h-1) * l * (∑ i, D i) +
        v^2 * (perRow l h m (Fintype.card J) * ∑ x, r x)) := by
  let R := fun i => Classical.choice (make_slots (P i) r H k)
  apply (Nat.mul_le_mul_left (h-1) (mass_kept lim cert p R w)).trans
  rw [Nat.mul_add, Finset.mul_sum _ _ (h-1)]
  have b := sum_le_sum (s := univ) fun s _ => sum_charge lim fee R M s q hh hl slope
  rw [sum_const, smul_eq_mul, card_univ, Fintype.card_fin] at b
  exact Nat.add_le_add_left b _


end Erdos917.ColumnElim
