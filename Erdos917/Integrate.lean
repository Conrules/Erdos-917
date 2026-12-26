import Erdos917.Layer
import Erdos917.Average

/-!
# Summing the level inequalities

The threshold average of the weighted missing-pair contribution of
one pair is bounded by `k^2`. No regularity of the loads is needed.
-/

namespace Erdos917
open Finset

variable {X Y : Type*} [Fintype X] [Fintype Y]
variable {L R k : ℕ}

theorem average_card (D : X → ℕ) (hd : ∀ x, D x ≤ L) :
    average k L (fun s => ((level D s).card : ℝ)) = ∑ x, retention k (D x) := by
  have he (s : ℕ) : ((level D s).card : ℝ) = ∑ x, if D x ≤ s then (1 : ℝ) else 0 := by
    simp only [level, sum_boole]
  simp_rw [he]
  rw [average_sum]
  exact sum_congr rfl fun x _ => average_level (hd x)

theorem average_weight {d : ℕ} (hd : d ≤ L) :
    average k L (fun s => (weight k s d : ℝ)) ≤ k := by
  simpa only [weight, Nat.cast_ite, Nat.cast_add, Nat.cast_zero] using
    (average_next (k := k) hd)

private theorem pair_average {d e : ℕ} (hd : d ≤ L) (he : e ≤ R) {c : ℝ} (hc : 0 ≤ c) :
    average k L (fun s => average k R (fun t =>
      (weight k s d : ℝ) * weight k t e * c)) ≤ (k : ℝ) * k * c := by
  simp_rw [average_mul, mul_average, average_mul]
  have hn : 0 ≤ average k R (fun t => (weight k t e : ℝ)) := by
    have hz := average_mono (k := k) (L := R) (f := fun _ => 0)
      (g := fun t => (weight k t e : ℝ)) (fun _ => Nat.cast_nonneg _)
    simpa [average] using hz
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (average_weight hd) (average_weight he) hn (Nat.cast_nonneg _)) hc

/-- Any family of level bounds with a uniform loss gives a single
product bound in terms of the two retention sums. -/
theorem integrateLevels (H : X → Y → Prop) (D : X → ℕ) (E : Y → ℕ)
    (hd : ∀ x, D x ≤ L) (he : ∀ y, E y ≤ R) (err : ℕ)
    (bound : ∀ s t, k * k * ((level D s).card * (level E t).card) ≤
      (∑ x, ∑ y, weight k s (D x) * weight k t (E y) * gap H x y) + err) :
    (k : ℝ) * k * ((∑ x, retention k (D x)) * (∑ y, retention k (E y))) ≤
      (k : ℝ) * k * missing H + err := by
  let left (s t : ℕ) := (k : ℝ) * k * (((level D s).card : ℝ) * (level E t).card)
  let F (s t : ℕ) (x : X) (y : Y) :=
    (weight k s (D x) : ℝ) * weight k t (E y) * gap H x y
  have each (s t : ℕ) : left s t ≤ (∑ x, ∑ y, F s t x y) + (err : ℝ) := by
    unfold left F
    exact_mod_cast bound s t
  have all := average_mono (k := k) (L := L) fun s =>
    average_mono (k := k) (L := R) fun t => each s t
  have lhs : average k L (fun s => average k R (fun t => left s t)) =
      (k : ℝ) * k * ((∑ x, retention k (D x)) * (∑ y, retention k (E y))) := by
    unfold left
    simp_rw [mul_average, average_mul, average_card D hd, average_card E he]
  rw [← lhs]
  refine all.trans ?_
  simp_rw [average_add, average_sum]
  apply add_le_add
  · rw [missing_eq_sum, Nat.cast_sum]
    simp_rw [Nat.cast_sum, mul_sum]
    exact sum_le_sum fun x _ => sum_le_sum fun y _ =>
      pair_average (hd x) (he y) (Nat.cast_nonneg _)
  · exact (average_mono fun _ => average_const_le (Nat.cast_nonneg err)).trans
      (average_const_le (Nat.cast_nonneg err))

end Erdos917
