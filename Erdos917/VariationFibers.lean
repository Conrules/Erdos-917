import Erdos917.VariationLinks
import Erdos917.SelectorScale

/-!
# Summing the single-column contribution over all copies
-/

namespace Erdos917.Variation
open Finset SimpleGraph
open scoped Classical

noncomputable section

open Charge Draw Real
open Selector (Spot row link copies flagged trim mem_link trim_sub weight)

variable {V I : Type*} [Fintype V] {A N : V → Finset V} {R : V → V → Finset V}
  {k L H q n s v m : ℝ} {x y z : V} {t : ℕ} {f : I → V} {W : Finset V}
  {sym : ∀ x z, R x z = R z x}

variable [Fintype I]

def fiber (A : V → Finset V) (R : V → V → Finset V) (f : I → V)
    (p b c : Spot I W) : ℝ :=
  if b.1 = c.1 then triCell A R (f c.1) (row p) (row b) (row c) else 0

omit [Fintype I] in
theorem fiber_nn (A : V → Finset V) (R : V → V → Finset V) (f : I → V)
    (p b c : Spot I W) : 0 ≤ fiber A R f p b c := by
  unfold fiber
  split
  · exact triCell_nn _ _ _ _ _ _
  exact le_rfl

theorem slice_fiber (A : V → Finset V) (R : V → V → Finset V) (f : I → V)
    (p b : Spot I W) :
    (∑ c : Spot I W, fiber A R f p b c) =
      ∑ z ∈ W, triCell A R (f b.1) (row p) (row b) z := by
  rw [Fintype.sum_prod_type,sum_eq_single b.1]
  · simp only [fiber,if_true]
    exact sum_coe_sort W _
  · intro i _ out
    simp [fiber,Ne.symm out]
  simp

theorem pair_fiber (A : V → Finset V) (R : V → V → Finset V) (f : I → V)
    (p : Spot I W) :
    (∑ b : Spot I W, ∑ c : Spot I W, fiber A R f p b c) ≤
      ∑ i, ∑ y, ∑ z, triCell A R (f i) (row p) y z := by
  simp_rw [slice_fiber]
  rw [Fintype.sum_prod_type]
  refine sum_le_sum fun i _ => ?_
  let g (y : V) := ∑ z ∈ W, triCell A R (f i) (row p) y z
  change (∑ y : W, g y) ≤ _
  rw [sum_coe_sort W g]
  refine (sum_le_sum (g:=fun y => ∑ z, triCell A R (f i) (row p) y z)
    (fun y _ => sum_le_sum_of_subset_of_nonneg (subset_univ W)
      (fun z _ _ => triCell_nn _ _ _ _ _ z))).trans ?_
  exact sum_le_sum_of_subset_of_nonneg (subset_univ W)
    (fun y _ _ => sum_nonneg fun z _ => triCell_nn _ _ _ _ y z)

theorem all_fibers (A : V → Finset V) (R : V → V → Finset V) (f : I → V)
    (W : Finset V) (few : ∀ u, trianglesAt A R u ≤ H) :
    (∑ p : Spot I W, ∑ b : Spot I W, ∑ c : Spot I W, fiber A R f p b c) ≤
      (Fintype.card I:ℝ)^2*H := by
  have u := sum_le_sum (s:=univ) fun p _ => pair_fiber A R f (p : Spot I W)
  refine u.trans ?_
  rw [sum_comm]
  have step (i : I) :
      (∑ p : Spot I W, ∑ y, ∑ z, triCell A R (f i) (row p) y z) ≤
        (Fintype.card I:ℝ)*H := by
    refine (Selector.row_sum I W (fun x => ∑ y, ∑ z, triCell A R (f i) x y z)
      (fun x => sum_nonneg fun y _ => sum_nonneg fun z _ => triCell_nn _ _ _ x y z)).trans ?_
    exact mul_le_mul_of_nonneg_left (few (f i)) (Nat.cast_nonneg _)
  refine (sum_le_sum (s:=univ) fun i _ => step i).trans_eq ?_
  rw [sum_const,card_univ,nsmul_eq_mul,sq,mul_assoc]

end

end Erdos917.Variation
