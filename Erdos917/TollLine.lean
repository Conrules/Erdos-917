import Erdos917.GradeLinear

/-!
# Supporting lines with separate weights at each entry
-/

namespace Erdos917.ColumnElim
open Finset Module Submodule
open scoped Classical

variable {X Y D : Type*}
  [AddCommGroup D] [Module ℚ D] [FiniteDimensional ℚ D]
  [Fintype X] [Fintype Y]
  {l h m : ℕ}
  {N M : Y → Finset X} {a : Y → X → D} {C : ∀ y, Chain l (a y) (N y)}
  {v w : Y → X → ℕ} {u : Y → ℕ}

omit [Fintype X] [FiniteDimensional ℚ D] in
theorem Chain.band_mass {S : Finset X} {a : X → D} (C : Chain l a S)
    (f : X → ℕ) (n : ℕ) :
    (∑ i ∈ range n, ∑ x ∈ C.band i, f x) = ∑ x ∈ C.atLevel n, f x := by
  induction n with
  | zero => simp [C.base]
  | succ i ih =>
    rw [sum_range_succ, ih, ← C.split]
    exact (sum_union (disjoint_sdiff_self_right)).symm

omit [Fintype X] in
theorem Chain.toll {S : Finset X} {a : X → D} (C : Chain l a S)
    {w v : X → ℕ} {u : ℕ}
    (slope : ∀ x ∈ S, ∀ i < l, w x ≤ u^2*i + v x*price l i) :
    (∑ x ∈ S, w x) ≤ u^2 * (l * finrank ℚ (rows a S)) +
      ∑ i ∈ range l, price l i * ∑ x ∈ C.band i, v x := by
  have one (i : ℕ) (hi : i ∈ range l) :
      (∑ x ∈ C.band i, w x) ≤ u^2*(i*(C.band i).card) +
        price l i * ∑ x ∈ C.band i, v x := by
    have r := sum_le_sum (s := C.band i) fun x hx =>
      slope x ((C.step i).2.1 (mem_sdiff.mp hx).1) i (mem_range.mp hi)
    rw [sum_add_distrib, sum_const, smul_eq_mul, Nat.mul_comm (C.band i).card,
      Nat.mul_assoc, ← Finset.sum_mul, Nat.mul_comm _ (price l i)] at r
    exact r
  have t := sum_le_sum one
  rw [C.band_mass, C.top, sum_add_distrib, ← Finset.mul_sum] at t
  exact t.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ C.raw_bill) _)

omit [Fintype X] in
theorem table_toll (C : ∀ y, Chain l (a y) (N y))
    (slope : ∀ y, ∀ x ∈ N y, ∀ i < l, w y x ≤ (u y)^2*i + v y x*price l i) :
    (∑ y, ∑ x ∈ N y, w y x) ≤
      (∑ y, (u y)^2 * (l * finrank ℚ (rows (a y) (N y)))) +
      ∑ i ∈ range l, price l i * ∑ y, ∑ x ∈ bands C i y, v y x := by
  have e := sum_le_sum (s := univ) fun y _ => (C y).toll (slope y)
  rw [sum_add_distrib, sum_comm (s := univ) (t := range l)] at e
  simp only [Finset.mul_sum]
  simp only [Finset.mul_sum] at e
  exact e


end Erdos917.ColumnElim
