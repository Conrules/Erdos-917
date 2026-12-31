import Erdos917.GradeRisk

/-!
# Applying the row weights to a finite array
-/

namespace Erdos917.ColumnElim
open Finset Module Submodule
open scoped Classical

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- Number of positions missing in row x. Missing here includes
every unmarked position in the ambient rectangle. -/
noncomputable def blanks (M : Y → Finset X) (x : X) : ℕ :=
  (univ.filter fun y => x ∉ M y).card

omit [Fintype X] in
theorem blanks_count (M : Y → Finset X) (x : X) :
    blanks M x + (univ.filter fun y => x ∈ M y).card = Fintype.card Y := by
  rw [blanks, Nat.add_comm, card_filter_add_card_filter_not, card_univ]

theorem blanks_total (M : Y → Finset X) :
    (∑ x, blanks M x) + (∑ y, (M y).card) = Fintype.card X * Fintype.card Y := by
  have e := sum_congr (s₁ := univ) (s₂ := univ) rfl fun x _ => blanks_count M x
  rw [sum_add_distrib, sum_const, card_univ, smul_eq_mul] at e
  rw [← e]
  congr 1
  simp only [card_filter]
  rw [sum_comm]
  simp

omit [Fintype X] in
theorem missed_const (M : Y → Finset X) (u : ℕ) (x : X) :
    missedWeight M (fun _ => u) x = blanks M x * u^2 := by
  unfold missedWeight blanks
  rw [card_filter, Finset.sum_mul]
  exact sum_congr rfl fun y _ => by by_cases hx : x ∈ M y <;> simp [hx]

theorem mass_const (M : Y → Finset X) (r : X → ℕ) (w : ℕ) :
    mass M r (fun _ => w) = w * ∑ x, (univ.filter fun y => x ∈ M y).card * r x := by
  unfold mass
  rw [← Finset.mul_sum]
  congr 1
  have e (y : Y) : (∑ x ∈ M y, r x) = ∑ x, if x ∈ M y then r x else 0 := by
    rw [← sum_filter, filter_mem_eq_inter, univ_inter]
  simp only [e]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [← sum_filter, sum_const, smul_eq_mul]

noncomputable def rowScale (M : Y → Finset X) (U : ℕ) (x : X) :=
  exposure (Fintype.card X) U (blanks M x)

theorem mass_floor (M : Y → Finset X) (U w : ℕ) :
    w * (Fintype.card Y * ∑ x, rowScale M U x) ≤
      mass M (rowScale M U) (fun _ => w) + w * (Fintype.card X * U^2) := by
  have e (x : X) : Fintype.card Y * rowScale M U x ≤
      (univ.filter fun y => x ∈ M y).card * rowScale M U x + U^2 := by
    have c := exposure_cost (Fintype.card X) U (blanks M x)
    have eq := congrArg (fun z => z * rowScale M U x) (blanks_count M x)
    rw [Nat.add_mul, Nat.mul_comm (blanks M x)] at eq
    change rowScale M U x * blanks M x ≤ U^2 at c
    omega
  have s := sum_le_sum (s := univ) fun x _ => e x
  rw [← Finset.mul_sum, sum_add_distrib, sum_const, card_univ, smul_eq_mul] at s
  rw [mass_const, ← Nat.mul_add]
  exact Nat.mul_le_mul_left _ s


end Erdos917.ColumnElim
