import Erdos917.GradeSlope
import Erdos917.GradeTable

/-!
# Column-dependent supporting lines for the weighted count
-/

namespace Erdos917.ColumnElim
open Finset Module Submodule
open scoped Classical

variable {X Y J D : Type*}
  [AddCommGroup D] [Module ℚ D] [FiniteDimensional ℚ D]

variable {l : ℕ} {a : X → D} {N : Finset X}

theorem Chain.raw_bill (C : Chain l a N) :
    ∑ i ∈ range l, i * (C.band i).card ≤ l * finrank ℚ (rows a N) := by
  have b := C.bill
  simp only [Nat.succ_mul, sum_add_distrib, C.band_sum, C.top] at b
  omega

theorem Chain.line (C : Chain l a N) {u v w : ℕ}
    (slope : w + u^2 + v^2*(l+1) ≤ 2*u*v*l) :
    w * N.card ≤ u^2 * (l * finrank ℚ (rows a N)) +
      v^2 * (∑ i ∈ range l, price l i * (C.band i).card) := by
  have h := sum_le_sum (s := range l) fun i hi =>
    Nat.mul_le_mul_right (C.band i).card (price_line (mem_range.mp hi) slope)
  simp only [Nat.add_mul, sum_add_distrib, Nat.mul_assoc, ← Finset.mul_sum,
    C.band_sum, C.top] at h
  exact h.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ C.raw_bill) _)

theorem table_line [Fintype Y] {a : Y → X → D} {N : Y → Finset X}
    (C : ∀ y, Chain l (a y) (N y)) {u w : Y → ℕ} {v : ℕ}
    (slope : ∀ y, w y + (u y)^2 + v^2*(l+1) ≤ 2*u y*v*l) :
    (∑ y, w y * (N y).card) ≤
      (∑ y, (u y)^2 * (l * finrank ℚ (rows (a y) (N y)))) +
      v^2 * (∑ i ∈ range l, price l i * volume univ (bands C i) N) := by
  have h := sum_le_sum (s := univ) (fun y _ => (C y).line (slope y))
  rw [sum_add_distrib, ← Finset.mul_sum _ _ (v^2), sum_comm (s := univ) (t := range l)] at h
  have one (i : ℕ) : volume univ (bands C i) N = ∑ y, ((C y).band i).card := by
    apply sum_congr rfl
    intro y _
    exact congrArg Finset.card (inter_eq_right.mpr
      (show bands C i y ⊆ N y from sdiff_subset.trans ((C y).step i).2.1))
  simp only [one, Finset.mul_sum]
  simp only [Finset.mul_sum] at h
  exact h


end Erdos917.ColumnElim
