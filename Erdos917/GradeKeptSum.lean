import Erdos917.GradeSample
import Erdos917.GradeLong

/-!
# Counting row weights by their integer thresholds
-/

namespace Erdos917.ColumnElim
open Finset Module Submodule
open scoped Classical

variable {X Y I J : Type*} {P : I → Finset X} {Q : J → Finset Y}
  {N M : Y → Finset X} {k H t m n l h v : ℕ} {r : X → ℕ} {u w : Y → ℕ}
  [Fintype X] [Fintype Y]

/-- The weight of a marked position is the product of the weights of
its row and column. -/
noncomputable def mass (M : Y → Finset X) (r : X → ℕ) (w : Y → ℕ) : ℕ :=
  ∑ y, w y * ∑ x ∈ M y, r x

theorem total_mass (lim : ∀ x, r x ≤ H) (M : Y → Finset X) (w : Y → ℕ) :
    (∑ t ∈ range H, ∑ y, w y * (M y ∩ window r t).card) = mass M r w := by
  rw [sum_comm]
  exact sum_congr rfl fun y _ => by rw [← Finset.mul_sum, windows_sum lim]

theorem mass_kept (lim : ∀ x, r x ≤ H)
    (cert : ∀ y, ∀ x ∈ M y, ∃ i j L Z, Cut N (P i) (Q j) y x L Z)
    (p : PrivateBound (fun i => (P i : Set X)) n)
    (R : ∀ i, Slots (P i) r H k) (w : Y → ℕ) :
    (k-1) * mass M r w ≤ H*((k-1)*(2*k*n)*(∑ y, w y)) +
      ∑ s, ∑ t ∈ range H, ∑ y, w y * (kept Q N M R t s y).card := by
  have row (t : ℕ) (ht : t ∈ range H) (y : Y) :
      (k-1) * (w y * (M y ∩ window r t).card) ≤
        (k-1)*(2*k*n)*w y + ∑ s, w y * (kept Q N M R t s y).card := by
    rw [Nat.mul_left_comm, Nat.mul_comm ((k-1)*(2*k*n)) (w y), ← Finset.mul_sum, ← Nat.mul_add]
    exact Nat.mul_le_mul_left _ (kept_total cert p R (mem_range.mp ht) y)
  have b (t : ℕ) (ht : t ∈ range H) :
      (k-1) * (∑ y, w y * (M y ∩ window r t).card) ≤
        (k-1)*(2*k*n)*(∑ y, w y) + ∑ s, ∑ y, w y * (kept Q N M R t s y).card := by
    have a := sum_le_sum (s := univ) fun y _ => row t ht y
    rw [← Finset.mul_sum, sum_add_distrib, ← Finset.mul_sum, sum_comm (s := univ)
      (t := univ) (f := fun y s => w y * (kept Q N M R t s y).card)] at a
    exact a
  have g := sum_le_sum b
  rw [← Finset.mul_sum, total_mass lim, sum_add_distrib, sum_const, card_range, smul_eq_mul,
    sum_comm (s := range H) (t := univ)] at g
  exact g


end Erdos917.ColumnElim
