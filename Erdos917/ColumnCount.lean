import Erdos917.ColumnCover

/-!
# A one-sided count from column ranks and private sets
-/

namespace Erdos917.ColumnElim
open Finset Module Submodule
open scoped Classical

variable {X Y J D W : Type*}
  [AddCommGroup D] [Module ℚ D] [FiniteDimensional ℚ D]
  [AddCommGroup W] [Module ℚ W] [FiniteDimensional ℚ W]
  {Q : J → Finset Y} {N M : Y → Finset X} {a : Y → X → D}
  {A : J → Y → Finset X} {u : J → Y → X → W} {B : J → Submodule ℚ W}

/-- A separate linear representation for each witness, using the same
source vectors a across all witnesses. The target sets can overlap. -/
structure Scheme (Q : J → Finset Y) (N M : Y → Finset X) (a : Y → X → D)
    (A : J → Y → Finset X) (u : J → Y → X → W) (B : J → Submodule ℚ W) : Prop where
  sub : ∀ y, M y ⊆ N y
  cover : ∀ y, ∀ x ∈ M y, ∃ j, y ∈ Q j ∧ x ∈ A j y
  rep : ∀ j, ∃ c L, Display (Q j) N (A j) a (u j) (B j) c L
  free : ∀ j P, (∀ y, P y ⊆ A j y) → Free (Q j) P (u j)

variable [Fintype X] [Fintype Y] [Fintype J]

omit [Fintype J] in
theorem Scheme.window {R : Y → Finset X}
    (h : Scheme Q N M a A u B) (k : ℕ)
    (sub : ∀ y, R y ⊆ N y) (tr : ∀ y, Trimmed (k+1) (a y) (R y))
    (j : J) :
    k * (∑ y ∈ Q j, (shared (· ≠ ·) (Q j) R (fun z => A j z ∩ R z) y).card) ≤
      2 * ((k+1) * finrank ℚ (B j) + Fintype.card X) := by
  obtain ⟨c, L, d⟩ := h.rep j
  have form : Display (Q j) R (fun z => A j z ∩ R z) a (u j) (B j) c L := by
    constructor
    · intro y hy x hx no
      exact d.support y hy x (sub y hx) fun ha => no (mem_inter.mpr ⟨ha, hx⟩)
    · exact fun y hy x hx => d.eq y hy x (sub y hx)
  exact form.twice k tr (fun _ => inter_subset_right)
    (h.free j _ (fun _ => inter_subset_left))

/-- Densely many independent targets require either many local dimensions,
a large private set or many error dimensions. -/
theorem Scheme.count (h : Scheme Q N M a A u B) {m : ℕ}
    (p : PrivateBound (fun j => (Q j : Set Y)) m) (k : ℕ) :
    k * (∑ y, (M y).card) ≤
      k * ((k+1) * (∑ y, finrank ℚ (rows (a y) (N y))) + Fintype.card X * m) +
      2 * ((k+1) * (∑ j, finrank ℚ (B j)) + Fintype.card J * Fintype.card X) := by
  choose R sub tr cost using fun y => trim (k+1) (a y) (N y)
  have ass : ∀ y, ∀ x ∈ M y, x ∈ R y → ∃ j, y ∈ Q j ∧ x ∈ A j y ∩ R y := by
    intro y x hx hr
    obtain ⟨j, hy, ha⟩ := h.cover y x hx
    exact ⟨j, hy, mem_inter.mpr ⟨ha, hr⟩⟩
  have tot := cover_sum (A := fun j y => A j y ∩ R y) h.sub sub ass p
  have cut := sum_le_sum (s := univ) fun y _ => cost y
  rw [sum_add_distrib, ← Finset.mul_sum] at cut
  have win := sum_le_sum (s := univ) fun j _ => h.window k sub tr j
  rw [← Finset.mul_sum, ← Finset.mul_sum, sum_add_distrib, ← Finset.mul_sum,
    sum_const, card_univ, smul_eq_mul] at win
  have bound : (∑ y, (M y).card) ≤
      ((k+1) * (∑ y, finrank ℚ (rows (a y) (N y))) + Fintype.card X * m) +
      ∑ j, ∑ y ∈ Q j, (shared (· ≠ ·) (Q j) R (fun z => A j z ∩ R z) y).card := by
    omega
  exact (Nat.mul_le_mul_left k bound).trans (by
    rw [Nat.mul_add]
    exact Nat.add_le_add_left win _)

end Erdos917.ColumnElim
