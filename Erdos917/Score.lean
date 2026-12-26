import Erdos917.Overlap
import Erdos917.Deviation

/-!
# Charging both kinds of error to the density gap

Use the degree deviation to remove the reciprocal weights in the
edge error. The key polynomial has a factor N - c and a positive
quadratic factor. Here N is the shifted order and c is the shifted
missing degree.
-/

namespace Erdos917
open Finset SimpleGraph

theorem remove_reciprocal {N c u : ℝ} (pos : 0 < c) (le : c ≤ N) (lo : 0 ≤ u)
    (hi : u ≤ c ^ 2) :
    3*u ≤ N * (7/5 * (u * (1/c)) + 2/5 * ((3*c - N)^2 / c)) := by
  have hN := pos.trans_le le
  have key : (15*c - 7*N) * u ≤ 2*N*(3*c-N)^2 := by
    rcases le_total (15*c - 7*N) 0 with neg | non
    · exact (mul_nonpos_of_nonpos_of_nonneg neg lo).trans (by positivity)
    have p : 0 ≤ 15*c^2 - 10*N*c + 2*N^2 := by
      linarith only [sq_nonneg (3*c-N),sq_nonneg N]
    exact (mul_le_mul_of_nonneg_left hi non).trans
      (by linarith only [mul_nonneg (sub_nonneg.mpr le) p])
  field_simp
  linarith only [key]

variable {V : Type*} [Fintype V] (F : SimpleGraph V)

noncomputable def anchorScore (x : V) : ℝ :=
  rowLoss F x + scaleN V / 5 * deviation F x

theorem row_le_score (x : V) : (rowLoss F x : ℝ) ≤ anchorScore F x :=
  le_add_of_nonneg_right (mul_nonneg (div_nonneg (scaleN_pos V).le (by norm_num))
    (deviation_nonneg F x))

theorem score_nonneg (x : V) : 0 ≤ anchorScore F x :=
  (Nat.cast_nonneg _).trans (row_le_score F x)

theorem deviation_le_score (x : V) : scaleN V / 5 * deviation F x ≤ anchorScore F x :=
  le_add_of_nonneg_left (Nat.cast_nonneg _)

theorem inside_unweight (x : V) : 3 * (insideArcs F x : ℝ) ≤
    scaleN V * (7/5 * ((insideArcs F x : ℝ) * recipWeight F 2 x) + 2/5 * deviation F x) := by
  refine remove_reciprocal (cost_pos F (by norm_num) x) (cost_le F x) (Nat.cast_nonneg _) ?_
  have p : (insideArcs F x : ℝ) ≤ (lack F x : ℝ)^2 := by exact_mod_cast insideArcs_le F x
  unfold cost
  exact p.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith) 2)

variable {F}

/-- A density above a proposed bound gives a small total score. -/
theorem ReciprocalLinks.score_bound (h : ReciprocalLinks F 2) :
    ∑ x, anchorScore F x ≤ scaleN V * (2 * scaleN V ^ 2 - 3 * (arcs F).card) := by
  have sum := sum_le_sum (s := (univ : Finset V)) (fun x _ => inside_unweight F x)
  rw [← mul_sum,← mul_sum,sum_add_distrib,← mul_sum,← mul_sum] at sum
  unfold anchorScore
  rw [sum_add_distrib,← mul_sum,rowLoss_total]
  have pos := (scaleN_pos V).le
  linarith only [sum,mul_le_mul_of_nonneg_left h.weighted_inside pos,
    mul_le_mul_of_nonneg_left h.deviation_budget pos]

end Erdos917
