import Erdos917.EdgeLoss
import Erdos917.DistanceCost

/-!
# Summing the two-vertex constraints

Take one quarter of the shifted order as the slope. The distance
from a short interval absorbs differences in the two missing degrees
and the lower bound on the size of the common neighborhood.
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] (F : SimpleGraph V)

noncomputable def endpointCost (x : V) : ℝ :=
  scaleN V / 4 * costDistance (scaleN V) (cost F 2 x)

theorem distance_interval (N x : ℝ) :
    0 ≤ costDistance N x ∧ 0.317*N - x ≤ costDistance N x ∧
    x - 0.3415*N ≤ costDistance N x :=
  ⟨le_max_left _ _,(le_max_left _ _).trans (le_max_right _ _),
    (le_max_right _ _).trans (le_max_right _ _)⟩

variable {F} {G : SimpleGraph V}

theorem Narrow.endpoint_bound (nar : Narrow G F) (crit : EdgeCritical G 5)
    (le : F ≤ G) {a b : V} (ab : F.Adj a b) :
    0.048 * scaleN V ^ 2 - 2 * scaleN V ≤
      ((rowLoss F a : ℝ) + endpointCost F a) + ((rowLoss F b : ℝ) + endpointCost F b) +
      scaleN V / 2 * overlap F a b := by
  let s := 0.317 * scaleN V - costDistance (scaleN V) (cost F 2 a) -
    costDistance (scaleN V) (cost F 2 b) - 2 * overlap F a b - 8
  obtain ⟨ua,la,ha⟩ := distance_interval (scaleN V) (cost F 2 a)
  obtain ⟨ub,lb,hb⟩ := distance_interval (scaleN V) (cost F 2 b)
  have h := nar.edge_line crit le ab (u := scaleN V / 4) (s := s)
    (div_nonneg (scaleN_pos V).le (by norm_num))
    (by unfold s; linarith only [la,ub]) (by unfold s; linarith only [lb,ua])
    (by unfold s; linarith only [ha,hb,Nat.cast_nonneg (α := ℝ) (overlap F a b)])
  unfold s at h
  unfold endpointCost
  linarith only [h]

theorem Narrow.endpoint_total (nar : Narrow G F) (crit : EdgeCritical G 5) (le : F ≤ G) :
    (arcs F).card * (0.048 * scaleN V ^ 2 - 2 * scaleN V) ≤
      2 * (∑ x, (1.25 * scaleN V - cost F 2 x) * (rowLoss F x : ℝ)) +
      ∑ x, 2 * (scaleN V - cost F 2 x) * endpointCost F x := by
  let w (x : V) := (rowLoss F x : ℝ) + endpointCost F x
  let r := 0.048 * scaleN V ^ 2 - 2 * scaleN V
  have rev : (∑ x, ∑ y ∈ outNbr F x, w y) = ∑ x, ∑ _y ∈ outNbr F x, w x :=
    sum_reverse (R := F.Adj) (fun _ _ e => e.symm) (fun _ y => w y)
  have raw : (∑ x, ∑ _y ∈ outNbr F x, r) ≤
      ∑ x, ∑ y ∈ outNbr F x, (w x + w y + scaleN V / 2 * overlap F x y) :=
    sum_le_sum fun _ _ => sum_le_sum fun _ hy => nar.endpoint_bound crit le ((mem_outNbr F).mp hy)
  simp only [sum_add_distrib] at raw
  rw [rev] at raw
  simp only [sum_const,nsmul_eq_mul,← sum_mul,← mul_sum,← Nat.cast_sum] at raw
  rw [arcs_count]
  refine raw.trans_eq ?_
  simp only [mul_sum,← sum_add_distrib,Nat.cast_sum]
  apply sum_congr rfl
  intro x _
  have eq : ((outNbr F x).card : ℝ) = scaleN V - cost F 2 x := by linarith only [nbr_cost F x]
  unfold w rowLoss
  rw [eq,Nat.cast_sum,← mul_sum]
  ring

end Erdos917
