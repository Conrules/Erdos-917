import Erdos917.TollRows

/-!
# Total weight retained after choosing representatives
-/

namespace Erdos917.ColumnElim
open Finset Module Submodule
open scoped Classical

variable {X Y I J : Type*} {P : I → Finset X} {Q : J → Finset Y}
  {N M : Y → Finset X} {k H t m n l h B H₁ : ℕ} {r : X → ℕ} {u : Y → ℕ} {v w : Y → X → ℕ} {z : J → ℕ}
  [Fintype X] [Fintype Y]

theorem paid_mass (lim : ∀ x, r x ≤ H) (maxw : ∀ y x, w y x ≤ H₁)
    (cert : ∀ y, ∀ x ∈ M y, ∃ i j L Z, v y x ≤ z j ∧ Cut N (P i) (Q j) y x L Z)
    (p : PrivateBound (fun i => (P i : Set X)) n)
    (R : ∀ i, Slots (P i) r H k) :
    (k-1) * (∑ y, ∑ x ∈ M y, r x * w y x) ≤
      H*(Fintype.card Y*((k-1)*(2*k*n)*H₁)) +
      ∑ s, ∑ t ∈ range H, ∑ y, ∑ x ∈ paid v z Q N M R t s y, w y x := by
  have b (t : ℕ) (ht : t ∈ range H) :
      (k-1) * (∑ y, ∑ x ∈ M y ∩ window r t, w y x) ≤
        Fintype.card Y*((k-1)*(2*k*n)*H₁) +
          ∑ s, ∑ y, ∑ x ∈ paid v z Q N M R t s y, w y x := by
    have a := sum_le_sum (s := univ) fun y _ => paid_row maxw cert p R (mem_range.mp ht) y
    rw [← Finset.mul_sum, sum_add_distrib, sum_const, smul_eq_mul, card_univ, sum_comm
      (s := univ) (t := univ)
      (f := fun y s => ∑ x ∈ paid v z Q N M R t s y, w y x)] at a
    exact a
  have g := sum_le_sum b
  rw [← Finset.mul_sum, sum_add_distrib, sum_const, card_range, smul_eq_mul,
    sum_comm (s := range H) (t := univ),
    sum_comm (s := range H) (t := univ)] at g
  simp only [weighted_windows lim] at g
  exact g


end Erdos917.ColumnElim
