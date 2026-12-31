import Erdos917.TollThreshold

/-!
# Threshold sums for a pair of entry prices
-/

namespace Erdos917.ColumnElim
open Finset Module Submodule
open scoped Classical

variable {X Y I J : Type*}
  {P : I → Finset X} {Q : J → Finset Y}
  {N M : Y → Finset X} {k H t m n l h B H₁ L : ℕ}
  {r : X → ℕ} {u : Y → ℕ} {v w a : Y → X → ℕ} {z : J → ℕ} {d D : I → ℕ}

theorem price_clipped (L p a : ℕ) :
    (∑ t ∈ range L, if t < p then a else 0) = min L p * a := by
  have sets : (range L).filter (fun t => t < p) = range (min L p) := by
    ext t
    simp
  rw [← sum_filter,sets,sum_const,smul_eq_mul,card_range]

theorem price_reps [Fintype I] (L : ℕ) (d D : I → ℕ) :
    (∑ t ∈ range L, ∑ i, if t < d i then D i else 0) =
      ∑ i, min L (d i) * D i := by
  rw [sum_comm]
  exact sum_congr rfl fun i _ => price_clipped L (d i) (D i)

theorem price_marks [Fintype Y] (L : ℕ) (a w : Y → X → ℕ)
    (r : X → ℕ) (M : Y → Finset X) :
    (∑ t ∈ range L, ∑ y, ∑ x ∈ aboveMarks M a t y, r x * w y x) =
      ∑ y, ∑ x ∈ M y, min L (a y x) * (r x * w y x) := by
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  simp only [aboveMarks,sum_filter]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => price_clipped L (a y x) (r x * w y x)

theorem price_sum {S T : ℕ → ℕ} {c e b w r : ℕ}
    (step : ∀ t, c * (e * S t) ≤ b + k * (w * T t + r)) (L : ℕ) :
    c * (e * (∑ t ∈ range L, S t)) ≤
      L*b + k * (w * (∑ t ∈ range L, T t) + L*r) := by
  have h := sum_le_sum (s := range L) fun t _ => step t
  simpa only [sum_add_distrib,← Finset.mul_sum,sum_const,smul_eq_mul,card_range] using h


/-- Both prices are requested on the same certificate. The right price
may vary across entries, including entries of a common column. -/
theorem two_prices [Fintype X] [Fintype Y] [Fintype I] [Fintype J] (lim : ∀ x, r x ≤ H) (maxw : ∀ y x, w y x ≤ H₁)
    (cap : ∀ y x, (v y x)^2 ≤ B)
    (fee : ∀ i, ∀ x ∈ P i, r x * missedWeight N u x ≤ D i)
    (cert : ∀ y, ∀ x ∈ M y, ∃ i j L Z, a y x ≤ d i ∧ (v y x)^2 ≤ z j ∧
      Cut N (P i) (Q j) y x L Z)
    (p : PrivateBound (fun i => (P i : Set X)) n)
    (q : PrivateBound (fun j => (Q j : Set Y)) m)
    (hh : 1 ≤ h) (hl : 1 ≤ l) (k : ℕ)
    (slope : ∀ y, ∀ x ∈ M y, w y x + (u y)^2 + (v y x)^2*(l+1) ≤ 2*u y*v y x*l)
    (L : ℕ) :
    (h-1) * ((k-1) * (∑ y, ∑ x ∈ M y, min L (a y x) * (r x * w y x))) ≤
      L*((h-1) * (H*(Fintype.card Y*((k-1)*(2*k*n)*H₁)))) +
      k * ((h-1) * l * (∑ i, min L (d i) * D i) +
        L*(tollRow l h m B (∑ j, z j) * (∑ x, r x))) := by
  rw [← price_reps,← price_marks]
  exact price_sum (threshold_bound lim maxw cap fee cert p q hh hl k slope) L

end Erdos917.ColumnElim
