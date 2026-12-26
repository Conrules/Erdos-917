import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# A discrete threshold average

The weights telescope and are supported on finitely many thresholds.
At threshold `s`, the target uses the level `s` while the representatives
may use level `s + 1`. The shift is absorbed by the denominator of
`retention`.
-/

namespace Erdos917
open Finset

noncomputable section

/-- Retention probability for a point of load `d`. -/
def retention (k d : ℕ) : ℝ := (k : ℝ) / (k + (d : ℝ) + 1)

theorem retention_nonneg (k d : ℕ) : 0 ≤ retention k d := by
  unfold retention
  positivity

private def tail (k L d : ℕ) : ℝ := if d ≤ L then retention k d else 0

private theorem decreasing (k L s : ℕ) : tail k L (s + 1) ≤ tail k L s := by
  unfold tail
  by_cases h : s + 1 ≤ L
  · rw [if_pos h, if_pos (by omega)]
    unfold retention
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    push_cast
    linarith
  rw [if_neg h]
  split
  · exact retention_nonneg _ _
  · exact le_rfl

/-- Finite weighted average of a function of the threshold. The weights
have total mass at most one. -/
def average (k L : ℕ) (f : ℕ → ℝ) : ℝ :=
  ∑ s ∈ range (L + 1), (tail k L s - tail k L (s + 1)) * f s

variable {k L : ℕ}

theorem average_mono {f g : ℕ → ℝ} (h : ∀ s, f s ≤ g s) :
    average k L f ≤ average k L g :=
  sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (h s) (sub_nonneg.mpr (decreasing k L s))

theorem average_add (f g : ℕ → ℝ) :
    average k L (fun s => f s + g s) = average k L f + average k L g := by
  simp only [average, mul_add, sum_add_distrib]

theorem average_mul (f : ℕ → ℝ) (c : ℝ) :
    average k L (fun s => f s * c) = average k L f * c := by
  simp only [average, sum_mul, mul_assoc]

theorem mul_average (c : ℝ) (f : ℕ → ℝ) :
    average k L (fun s => c * f s) = c * average k L f := by
  simp only [average, mul_sum, mul_left_comm c]

theorem average_sum {X : Type*} [Fintype X] (f : ℕ → X → ℝ) :
    average k L (fun s => ∑ x, f s x) = ∑ x, average k L (fun s => f s x) := by
  unfold average
  simp only [mul_sum]
  exact sum_comm

/-- Telescoping, including the atom at the final threshold. -/
theorem average_level {d : ℕ} (hd : d ≤ L) :
    average k L (fun s => if d ≤ s then 1 else 0) = retention k d := by
  let f (s : ℕ) := tail k L (max s d)
  have step (s : ℕ) :
      (tail k L s - tail k L (s + 1)) * (if d ≤ s then 1 else 0) = f s - f (s + 1) := by
    by_cases h : d ≤ s
    · simp [f, h, max_eq_left (Nat.le_succ_of_le h)]
    · simp [f, h, max_eq_right (Nat.le_of_not_ge h), max_eq_right (by omega : s + 1 ≤ d)]
  unfold average
  rw [sum_congr rfl (fun i _ => step i), sum_range_sub']
  simp [f, tail, hd]

theorem average_const_le {c : ℝ} (hc : 0 ≤ c) :
    average k L (fun _ => c) ≤ c := by
  have h : retention k 0 ≤ 1 := by
    unfold retention
    rw [div_le_iff₀ (by positivity)]
    simp
  have he : average k L (fun _ => (1 : ℝ)) = retention k 0 := by
    simpa using average_level (k := k) (Nat.zero_le L)
  have le := mul_le_mul_of_nonneg_right h hc
  rw [← he, ← average_mul] at le
  simpa using le

/-- Even allowing the representatives the next higher level, the
weighted load averages to at most `k`. -/
theorem average_next {d : ℕ} (hd : d ≤ L) :
    average k L (fun s => if d ≤ s + 1 then (k : ℝ) + d else 0) ≤ k := by
  have he (s : ℕ) :
      (if d ≤ s + 1 then (k : ℝ) + d else 0) =
        (if d - 1 ≤ s then (1 : ℝ) else 0) * ((k : ℝ) + d) := by
    by_cases h : d ≤ s + 1
    · simp [h, show d - 1 ≤ s by omega]
    · simp [h, show ¬d - 1 ≤ s by omega]
  simp_rw [he]
  rw [average_mul, average_level (by omega : d - 1 ≤ L)]
  unfold retention
  calc
    _ ≤ (k : ℝ) / (k + ((d - 1 : ℕ) : ℝ) + 1) * (k + ((d - 1 : ℕ) : ℝ) + 1) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have e : (d : ℝ) ≤ ((d - 1 : ℕ) : ℝ) + 1 := by
        exact_mod_cast (by omega : d ≤ d - 1 + 1)
      linarith
    _ = _ := div_mul_cancel₀ _ (by positivity)

/-- A lower bound on the number of retained points, averaged over
thresholds, in terms of a budget for the sum of the loads. -/
theorem retention_sum {X : Type*} [Fintype X] (D : X → ℕ) {m : ℕ} (h : ∑ x, D x ≤ m) :
    (k : ℝ) * Fintype.card X ^ 2 / (((k : ℝ) + 1) * Fintype.card X + m) ≤
      ∑ x, retention k (D x) := by
  by_cases hx : Fintype.card X = 0
  · rw [hx]
    simpa using (sum_nonneg (s := univ) (fun x _ => retention_nonneg k (D x)))
  let g (x : X) := (k : ℝ) + (D x : ℝ) + 1
  have gp (x : X) (_hx : x ∈ univ) : 0 < g x := by unfold g; positivity
  have pos : 0 < ∑ x, g x := by
    have nonempty : (univ : Finset X).Nonempty :=
      card_pos.mp (by rw [card_univ]; exact Nat.pos_of_ne_zero hx)
    exact sum_pos gp nonempty
  have gle : ∑ x, g x ≤ ((k : ℝ) + 1) * Fintype.card X + m := by
    have realh : (∑ x, (D x : ℝ)) ≤ (m : ℝ) := by exact_mod_cast h
    simp only [g, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]
    linarith
  have cs := sq_sum_div_le_sum_sq_div univ (fun _ : X => (1 : ℝ)) gp
  simp only [sum_const, card_univ, nsmul_eq_mul, mul_one, one_pow] at cs
  rw [mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ((div_le_div_of_nonneg_left
    (sq_nonneg _) pos gle).trans cs) (by positivity) |>.trans_eq ?_
  simp only [mul_sum, ← mul_div_assoc, mul_one, retention, g]

end
end Erdos917
