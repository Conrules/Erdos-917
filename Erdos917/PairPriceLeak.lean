import Erdos917.PairBudget
import Erdos917.MarkedCost

/-!
# Paying for common neighbors of a private pair

The marked-edge bound controls the number of common neighbors of
a pair through their excess costs. The shared allowance can be
optimized even when different pairs have the same common neighbors.
-/

namespace Erdos917.Demand
open Finset SimpleGraph
open scoped Classical

theorem split_allowance {r T D k : ℝ} (hr : 0 ≤ r) (hd : 0 ≤ D)
    (hk : 0 ≤ k) (top : k ≤ 3) (fit : 3*r ≤ k*(3*T-2*r)) :
    ∃ L B : ℝ, 0 ≤ L ∧ 0 ≤ B ∧ L*r+3*B ≤ k*D ∧
      ∀ u C : ℝ, 0 ≤ u → u ≤ r → 0 ≤ C → C*(T-r+u) ≤ D → C*u ≤ L*u+B := by
  rcases hr.eq_or_lt with e | pos
  · refine ⟨0,0,le_rfl,le_rfl,by simpa using mul_nonneg hk hd,?_⟩
    intro u C hu ur _ _
    rw [show u = 0 by linarith only [hu,ur,e]]
    simp
  let L := k*(3-k)*D/(3*r)
  let B := k^2*D/9
  have rem := sub_nonneg.mpr top
  refine ⟨L,B,by unfold L; positivity,by unfold B; positivity,?_,?_⟩
  · unfold L B
    exact le_of_eq (by field_simp; ring)
  intro u C hu _ hc pay
  have step : 9*r*u ≤ (3*k*(3-k)*u+k^2*r)*(T-r+u) := by
    have z := mul_nonneg (sub_nonneg.mpr fit) (show 0 ≤ 3*(3-k)*u+k*r by positivity)
    have sq := mul_nonneg (mul_nonneg hk rem) (sq_nonneg (3*u-r))
    linarith only [z,sq]
  have a := mul_le_mul_of_nonneg_left pay (show 0 ≤ 3*k*(3-k)*u+k^2*r by positivity)
  unfold L B
  field_simp
  linarith only [a,mul_le_mul_of_nonneg_left step hc]

variable {V : Type*} [Fintype V] {F G : SimpleGraph V} {x y b : V}
    {D : Finset V} {d : ℝ}

theorem marked_reserve (crit : EdgeCritical G 5) (pair : Coupled G F) (le : F ≤ G)
    (floor : ∀ z ∈ D, d ≤ cost F 4 z) (center : ∀ z ∈ D, F.Adj b z)
    (bx : F.Adj b x) (by' : F.Adj b y) (xy : G.Adj x y) :
    (shared F D x y).card*(2*(Fintype.card V+2 : ℝ)-
      2*cost F 4 b-cost F 4 x-cost F 4 y-d) ≤ extraCost F D d := by
  let R := shared F D x y
  have point (z : V) (hz : z ∈ R) :
      2*(Fintype.card V+2 : ℝ)-2*cost F 4 b-cost F 4 x-cost F 4 y-d ≤ cost F 4 z-d := by
    obtain ⟨inside,zx,zy⟩ := mem_filter.mp hz
    linarith only [marked_cost crit pair le (center z inside) bx zx.symm by' zy.symm xy]
  have small := sum_le_sum point
  rw [sum_const,nsmul_eq_mul] at small
  exact small.trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun z hz _ => sub_nonneg.mpr (floor z hz)))

end Erdos917.Demand