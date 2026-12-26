import Erdos917.Endpoint
import Erdos917.Joint

/-!
# Summing the polynomial certificates

The exact change of weight on nonedges is paid by the ratio error
and part of the deviation. The remaining terms use the reciprocal
bound for each common neighborhood and the joint budget.
-/

namespace Erdos917
open SimpleGraph Finset

variable {V : Type*} [Fintype V] (F : SimpleGraph V)

theorem endpoint_local (x : V) :
    2 * (1.25 * scaleN V - cost F 2 x) * (insideArcs F x : ℝ) +
        2 * (scaleN V - cost F 2 x) * endpointCost F x +
        0.04 * scaleN V * (cost F 2 x * deviation F x) ≤
      0.64 * scaleN V ^ 2 * ((insideArcs F x : ℝ) * recipWeight F 2 x) +
        32/75 * scaleN V ^ 2 * deviation F x := by
  refine distance_bound (cost_pos F (by norm_num) x) (cost_le F x) (Nat.cast_nonneg _) ?_
  have p : (insideArcs F x : ℝ) ≤ (lack F x : ℝ)^2 := by exact_mod_cast insideArcs_le F x
  unfold cost
  exact p.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith) 2)

variable {F} {G : SimpleGraph V}

theorem ReciprocalLinks.endpoint_budget (h : ReciprocalLinks F 2) :
    2 * (∑ x, (1.25 * scaleN V - cost F 2 x) * (rowLoss F x : ℝ)) +
      (∑ x, 2 * (scaleN V - cost F 2 x) * endpointCost F x) ≤
      1.28 * scaleN V ^ 2 * (2 * scaleN V ^ 2 - 3 * (arcs F).card) := by
  have raw := sum_le_sum (s := (univ : Finset V)) (fun x _ => endpoint_local F x)
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum] at raw
  have aux : (∑ x, 2 * (1.25 * scaleN V - cost F 2 x) * (insideArcs F x : ℝ)) =
      2 * (∑ x, (1.25 * scaleN V - cost F 2 x) * (insideArcs F x : ℝ)) := by
    simp_rw [mul_assoc (2 : ℝ),mul_sum]
  rw [aux] at raw
  rw [weighted_exchange]
  linarith only [raw,squaredGaps_bound F,
    mul_le_mul_of_nonneg_left h.weighted_inside (sq_nonneg (scaleN V)),
    mul_le_mul_of_nonneg_left h.joint_budget (sq_nonneg (scaleN V))]

theorem Narrow.endpoint_density (nar : Narrow G F) (crit : EdgeCritical G 5) (le : F ≤ G) :
    (arcs F).card * (3.888 * scaleN V ^ 2 - 2 * scaleN V) ≤ 2.56 * scaleN V ^ 4 := by
  linarith only [(nar.endpoint_total crit le).trans (nar.links crit le).endpoint_budget]

theorem Narrow.arcs_160_243 (nar : Narrow G F) (crit : EdgeCritical G 5) (le : F ≤ G) :
    ((arcs F).card : ℝ) ≤ 160/243 * scaleN V ^ 2 + 0.35 * scaleN V := by
  have p := scaleN_pos V
  have rough : 3 * ((arcs F).card : ℝ) ≤ 2 * scaleN V ^ 2 := by
    unfold scaleN
    linarith only [(nar.links crit le).arcs_bound (by norm_num),
      Nat.cast_nonneg (α := ℝ) (Fintype.card V)]
  apply le_of_mul_le_mul_left _ (pow_pos p 2)
  linarith only [nar.endpoint_density crit le,mul_le_mul_of_nonneg_left rough p.le,pow_pos p 3]

end Erdos917
