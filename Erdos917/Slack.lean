import Erdos917.Mass

/-!
# An exact decomposition of the density gap

The three errors come from the edge inequalities, the nonedges
and all ordered pairs, respectively. Each error is nonnegative.
No asymptotic argument enters this identity.
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] (F : SimpleGraph V) (k : ℝ)

/-- Sum of the errors in the edge inequalities. -/
noncomputable def edgeError : ℝ :=
  2 * (∑ x, ((outNbr F x).card : ℝ) * nonMass F k x) -
    (arcs F).card * (mass F k - 1)

/-- Error in the ratio comparison on nonedges. -/
noncomputable def nonedgeError : ℝ :=
  (∑ x, cost F k x * nonMass F k x) -
    ((Fintype.card V : ℝ)^2 - (arcs F).card)

/-- Error in the arithmetic-harmonic mean bound. -/
noncomputable def spread : ℝ := totalCost F k * mass F k - (Fintype.card V : ℝ)^2

private theorem combine_degrees :
    (∑ x, ((outNbr F x).card : ℝ) * nonMass F k x) +
      (∑ x, cost F k x * nonMass F k x) =
      ((Fintype.card V : ℝ) + k) * (∑ x, nonMass F k x) := by
  rw [← sum_add_distrib,mul_sum]
  refine sum_congr rfl fun x _ => ?_
  unfold cost
  rw [← add_mul,← add_assoc,← Nat.cast_add,out_lack]

variable {F k}

theorem ReciprocalLinks.edgeError_nonneg (h : ReciprocalLinks F k) (hk : 0 ≤ k) :
    0 ≤ edgeError F k :=
  sub_nonneg.mpr (charge_arcs F _ _ (fun _ _ => h.edge hk))

theorem nonedgeError_nonneg (F : SimpleGraph V) (hk : 0 ≤ k) :
    0 ≤ nonedgeError F k := sub_nonneg.mpr (nonMass_lower F hk)

theorem spread_nonneg (F : SimpleGraph V) (hk : 0 ≤ k) :
    0 ≤ spread F k := sub_nonneg.mpr (mass_lower F hk)

theorem mass_balance (F : SimpleGraph V) (hk : 0 ≤ k) :
    let n : ℝ := Fintype.card V
    let D : ℝ := (arcs F).card
    (D + 2*k*(n+k)) * mass F k + edgeError F k + 2 * nonedgeError F k =
      3 * D + 2*k*n := by
  dsimp only
  unfold edgeError nonedgeError
  have h := combine_degrees F k
  rw [nonMass_total F hk] at h
  linarith only [h]

/-- All three contributions to the finite density gap. -/
theorem density_balance (F : SimpleGraph V) (hk : 0 ≤ k) :
    let n : ℝ := Fintype.card V
    let D : ℝ := (arcs F).card
    D * (2*n^2 + k*n - 3*D) =
      (D + 2*k*(n+k)) * spread F k +
      (edgeError F k + 2 * nonedgeError F k) * totalCost F k := by
  dsimp only
  unfold spread
  have h := congrArg (fun t => t * totalCost F k) (mass_balance F hk)
  rw [totalCost_eq] at h ⊢
  linarith only [h]

/-- The edge inequalities and the two ratio bounds imply the finite
upper bound on the number of oriented edges. -/
theorem ReciprocalLinks.arcs_bound (h : ReciprocalLinks F k) (hk : 0 ≤ k) :
    3 * ((arcs F).card : ℝ) ≤
      2 * (Fintype.card V : ℝ)^2 + k * Fintype.card V := by
  rcases (Nat.cast_nonneg (α := ℝ) (arcs F).card).eq_or_lt with e | pos
  · rw [← e,mul_zero]
    positivity
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_right _ pos
  rw [density_balance F hk]
  exact add_nonneg (mul_nonneg (by positivity) (spread_nonneg F hk))
    (mul_nonneg (add_nonneg (h.edgeError_nonneg hk)
      (mul_nonneg (by norm_num) (nonedgeError_nonneg F hk))) (totalCost_nonneg F hk))

end Erdos917
