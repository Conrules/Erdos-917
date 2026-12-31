import Erdos917.PivotHigh

/-!
# A lower bound for the positive residuals, with the overlap correction
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] {F : SimpleGraph V} {a b c x y p : V} {t : ℝ}

theorem Pivot.reserve (h : Pivot F a b c) (g : PivotGap F a b p t) :
    (Fintype.card V - cost F 4 a - cost F 4 b + 8 + t + overlap F a p)*t +
      max (t + overlap F a p - overlap F a b) 0 * (cost F 4 c - cost F 4 b) ≤
        pivotMass F a b c (outNbr F a) := by
  let Z := outNbr F a ∩ outNbr F p
  have sub : Z ⊆ outNbr F a := inter_subset_left
  have pay (x : V) (hx : x ∈ Z) :
      t + (if x ∉ outNbr F b then cost F 4 c - cost F 4 b else 0) ≤ pivotCredit F a b c x := by
    obtain ⟨ax,px⟩ := mem_inter.mp hx
    rw [ite_not]
    exact h.high_credit g ((mem_outNbr F).mp ax) ((mem_outNbr F).mp px)
  have eq : Z.filter (fun x => x ∉ outNbr F b) = Z \ outNbr F b := by ext x; simp
  have e := sum_le_sum pay
  rw [sum_add_distrib,← sum_filter,eq,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul] at e
  have count : (Z.card : ℝ) =
      Fintype.card V - cost F 4 a - cost F 4 b + 8 + t + overlap F a p := g.size
  rw [← count]
  exact le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right g.difference
    (sub_nonneg.mpr h.order))) (e.trans (pivotMass_mono sub))

theorem Pivot.reserve_weak (h : Pivot F a b c) (g : PivotGap F a b p t) :
    (Fintype.card V - cost F 4 a - cost F 4 b + 8 + t)*t ≤
      pivotMass F a b c (outNbr F a) := by
  refine le_trans ?_ (h.reserve g)
  refine le_add_of_le_of_nonneg ?_ (mul_nonneg (le_max_right _ _) (sub_nonneg.mpr h.order))
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) g.nonneg

theorem Pivot.disjoint_account (h : Pivot F a b c) (g : PivotGap F a b p t) :
    pivotMass F a b c (absent F a) +
      (Fintype.card V - cost F 4 a - cost F 4 b + 8 + t + overlap F a p -
        (singleView F a b c).card)*t +
      max (t + overlap F a p - overlap F a b) 0 * (cost F 4 c - cost F 4 b) +
      4*(cost F 4 b-cost F 4 a) + 3*(cost F 4 c-cost F 4 b) ≤
        greedyFree F a b c := by
  linarith only [h.reserve g,h.account g,pivotMass_split F a b c]


end Erdos917
