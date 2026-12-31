import Erdos917.GradeEntries

/-!
# Summing the charges for one choice of representatives
-/

namespace Erdos917.ColumnElim
open Finset Module Submodule
open scoped Classical

variable {X Y I J : Type*} {P : I → Finset X} {Q : J → Finset Y}
  {N M : Y → Finset X} {k H t m n l h v : ℕ} {r : X → ℕ} {u w : Y → ℕ}
  [Fintype X] [Fintype Y] [Fintype I]
  {R : ∀ i, Slots (P i) r H k}
  [Fintype J]

omit [Fintype J] in
theorem missed_sum (lim : ∀ x, r x ≤ H)
    {D : I → ℕ} (fee : ∀ i, ∀ x ∈ P i, r x * missedWeight N u x ≤ D i)
    (R : ∀ i, Slots (P i) r H k) (s : Fin k) :
    (∑ t ∈ range H, ∑ y, (u y)^2 * (missedAt N R t s y).card) ≤ ∑ i, D i := by
  have one (t : ℕ) (y : Y) :
      (u y)^2 * (missedAt N R t s y).card =
        ∑ i, if i ∈ missedAt N R t s y then (u y)^2 else 0 := by
    rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, smul_eq_mul, Nat.mul_comm]
  simp only [one]
  conv_lhs =>
    arg 2
    ext t
    rw [sum_comm]
  rw [sum_comm]
  exact sum_le_sum fun i _ => slot_total lim fee R s i

theorem sum_charge (lim : ∀ x, r x ≤ H)
    {D : I → ℕ} (fee : ∀ i, ∀ x ∈ P i, r x * missedWeight N u x ≤ D i)
    (R : ∀ i, Slots (P i) r H k) (M : Y → Finset X) (s : Fin k)
    (p : PrivateBound (fun j => (Q j : Set Y)) m) (hh : 1 ≤ h) (hl : 1 ≤ l)
    (slope : ∀ y, w y + (u y)^2 + v^2*(l+1) ≤ 2*u y*v*l) :
    (h-1) * (∑ t ∈ range H, ∑ y, w y * (kept Q N M R t s y).card) ≤
      (h-1) * l * (∑ i, D i) + v^2 * (perRow l h m (Fintype.card J) * ∑ x, r x) := by
  have b := sum_le_sum (s := range H) fun t _ => kept_charge R N M t s p hh hl slope
  rw [← Finset.mul_sum, sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum _ _ (v^2),
    ← Finset.mul_sum _ _ (perRow l h m _), windows_total lim] at b
  exact b.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (missed_sum lim fee R s)) _)


end Erdos917.ColumnElim
