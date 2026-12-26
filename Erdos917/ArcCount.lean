import Erdos917.PairSum
import Erdos917.NarrowTrim
import Erdos917.Lack
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Summing over oriented edges
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] (F : SimpleGraph V)

/-- A fixed choice of a finite neighborhood without an adjacency instance. -/
noncomputable def outNbr (x : V) := univ.filter (F.Adj x)

@[simp] theorem mem_outNbr {x y : V} : y ∈ outNbr F x ↔ F.Adj x y := by
  simp [outNbr]

theorem out_lack (x : V) : (outNbr F x).card + lack F x = Fintype.card V := by
  unfold outNbr lack
  rw [card_filter_add_card_filter_not,card_univ]

theorem arcs_count : (arcs F).card = ∑ x, (outNbr F x).card := by
  simp only [arcs,outNbr,card_filter,Fintype.sum_prod_type]

theorem arcs_edges [DecidableRel F.Adj] : (arcs F).card = 2 * F.edgeFinset.card := by
  rw [arcs_count,← F.sum_degrees_eq_twice_card_edges]
  refine sum_congr rfl fun x _ => ?_
  have e : outNbr F x = F.neighborFinset x := by ext; simp
  rw [e,card_neighborFinset_eq_degree]

theorem lack_total :
    (∑ x, (lack F x : ℝ)) + (arcs F).card = (Fintype.card V : ℝ)^2 := by
  rw [arcs_count,Nat.cast_sum,add_comm,← sum_add_distrib]
  simp_rw [← Nat.cast_add,out_lack]
  rw [sum_const,card_univ,nsmul_eq_mul,sq]

/-- A pointwise bound on edges controls the degree-weighted sum. -/
theorem charge_arcs (q : V → ℝ) (r : ℝ)
    (edge : ∀ x y, F.Adj x y → r ≤ q x + q y) :
    (arcs F).card * r ≤ 2 * ∑ x, ((outNbr F x).card : ℝ) * q x := by
  have raw : (∑ x, ∑ _y ∈ outNbr F x, r) ≤
      ∑ x, ∑ y ∈ outNbr F x, (q x + q y) :=
    sum_le_sum fun x _ => sum_le_sum fun y hy => edge x y ((mem_outNbr F).mp hy)
  simp only [sum_add_distrib] at raw
  have rev : (∑ x, ∑ y ∈ outNbr F x, q y) = ∑ x, ∑ _y ∈ outNbr F x, q x :=
    sum_reverse (R := F.Adj) (fun _ _ e => e.symm) (fun _ y => q y)
  rw [rev,← two_mul] at raw
  simp only [sum_const,nsmul_eq_mul,← sum_mul] at raw
  rw [arcs_count,Nat.cast_sum]
  exact raw

end Erdos917
