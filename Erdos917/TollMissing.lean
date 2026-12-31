import Erdos917.TollMass
import Erdos917.TollCharge

/-!
# Entry weights and right witness prices in the missing pair inequality
-/

namespace Erdos917.ColumnElim
open Finset Module Submodule
open scoped Classical

variable {X Y I J : Type*} {P : I → Finset X} {Q : J → Finset Y}
  {N M : Y → Finset X} {k H t m n l h B H₁ : ℕ} {r : X → ℕ} {u : Y → ℕ} {v w : Y → X → ℕ} {z : J → ℕ}
  [Fintype X] [Fintype Y] [Fintype I]
  {R : ∀ i, Slots (P i) r H k}
  [Fintype J]

/-- The right-hand charge is proportional to the sum of the individual
witness prices. The maximum entry price occurs only in an error term. -/
theorem toll_missing (lim : ∀ x, r x ≤ H) (maxw : ∀ y x, w y x ≤ H₁)
    (cap : ∀ y x, v y x ≤ B)
    {D : I → ℕ} (fee : ∀ i, ∀ x ∈ P i, r x * missedWeight N u x ≤ D i)
    (cert : ∀ y, ∀ x ∈ M y, ∃ i j L Z, v y x ≤ z j ∧ Cut N (P i) (Q j) y x L Z)
    (p : PrivateBound (fun i => (P i : Set X)) n)
    (q : PrivateBound (fun j => (Q j : Set Y)) m)
    (hh : 1 ≤ h) (hl : 1 ≤ l) (k : ℕ)
    (slope : ∀ y, ∀ x ∈ M y, ∀ i < l, w y x ≤ (u y)^2*i + v y x*price l i) :
    (h-1) * ((k-1) * (∑ y, ∑ x ∈ M y, r x * w y x)) ≤
      (h-1) * (H*(Fintype.card Y*((k-1)*(2*k*n)*H₁))) +
      k * ((h-1) * l * (∑ i, D i) + tollRow l h m B (∑ j, z j) * (∑ x, r x)) := by
  let R := fun i => Classical.choice (make_slots (P i) r H k)
  apply (Nat.mul_le_mul_left (h-1) (paid_mass lim maxw cert p R)).trans
  rw [Nat.mul_add, Finset.mul_sum _ _ (h-1)]
  have b := sum_le_sum (s := univ) fun s _ => paid_sum lim cap fee R s q hh hl slope z
  rw [sum_const, smul_eq_mul, card_univ, Fintype.card_fin] at b
  exact Nat.add_le_add_left b _

/-- A convenient sufficient condition for the preceding inequality. -/
theorem priced_bridges (lim : ∀ x, r x ≤ H) (maxw : ∀ y x, w y x ≤ H₁)
    (cap : ∀ y x, (v y x)^2 ≤ B)
    {D : I → ℕ} (fee : ∀ i, ∀ x ∈ P i, r x * missedWeight N u x ≤ D i)
    (cert : ∀ y, ∀ x ∈ M y, ∃ i j L Z, (v y x)^2 ≤ z j ∧ Cut N (P i) (Q j) y x L Z)
    (p : PrivateBound (fun i => (P i : Set X)) n)
    (q : PrivateBound (fun j => (Q j : Set Y)) m)
    (hh : 1 ≤ h) (hl : 1 ≤ l) (k : ℕ)
    (slope : ∀ y, ∀ x ∈ M y, w y x + (u y)^2 + (v y x)^2*(l+1) ≤ 2*u y*v y x*l) :
    (h-1) * ((k-1) * (∑ y, ∑ x ∈ M y, r x * w y x)) ≤
      (h-1) * (H*(Fintype.card Y*((k-1)*(2*k*n)*H₁))) +
      k * ((h-1) * l * (∑ i, D i) + tollRow l h m B (∑ j, z j) * (∑ x, r x)) := by
  exact toll_missing lim maxw (v := fun y x => (v y x)^2) cap fee cert p q hh hl k
    (fun y x hx _ hi => price_line hi (slope y x hx))


end Erdos917.ColumnElim
