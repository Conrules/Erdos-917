import Erdos917.PivotPair

/-!
# Accounting for lower costs among neighbors of the first vertex
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] {F : SimpleGraph V} {a b c x y p : V} {t : ℝ}

structure PivotGap (F : SimpleGraph V) (a b p : V) (t : ℝ) : Prop where
  adj : F.Adj a p
  nonneg : 0 ≤ t
  atMin : cost F 4 p = cost F 4 b - t
  floor : ∀ x, F.Adj a x → cost F 4 b - t ≤ cost F 4 x

theorem Pivot.gap (h : Pivot F a b c) : ∃ p t, PivotGap F a b p t := by
  obtain ⟨p,mem,best⟩ := exists_min_image (outNbr F a) (cost F 4)
    ⟨b,(mem_outNbr F).mpr h.ab⟩
  refine ⟨p,cost F 4 b-cost F 4 p,(mem_outNbr F).mp mem,
    sub_nonneg.mpr (best _ ((mem_outNbr F).mpr h.ab)),?_,?_⟩
  · ring
  intro x ax
  rw [sub_sub_cancel]
  exact best x ((mem_outNbr F).mpr ax)

noncomputable def pivotCredit (F : SimpleGraph V) (a b c x : V) :=
  max (residualCost F a b c x) 0

noncomputable def pivotMass (F : SimpleGraph V) (a b c : V) (T : Finset V) :=
  ∑ x ∈ T, pivotCredit F a b c x

theorem Pivot.credit_bound (h : Pivot F a b c) (g : PivotGap F a b p t) (x : V) :
    pivotCredit F a b c x ≤ residualCost F a b c x +
      (if x ∈ singleView F a b c then t else 0) := by
  unfold pivotCredit
  rcases le_or_gt 0 (residualCost F a b c x) with pos|neg
  · rw [max_eq_left pos]
    exact le_add_of_nonneg_right (by split <;> first | exact g.nonneg | exact le_rfl)
  obtain ⟨mem,eq⟩ := h.negative neg
  rw [max_eq_right neg.le,if_pos mem,eq]
  linarith only [g.floor x (mem_singleView.mp mem).1]

theorem Pivot.account (h : Pivot F a b c) (g : PivotGap F a b p t) :
    pivotMass F a b c univ + 4*(cost F 4 b-cost F 4 a) + 3*(cost F 4 c-cost F 4 b) ≤
      greedyFree F a b c + (singleView F a b c).card*t := by
  have e := sum_le_sum (s:=univ) fun x _ => h.credit_bound g x
  rw [sum_add_distrib,← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul] at e
  unfold pivotMass
  linarith only [e,residual_total F a b c]

theorem Pivot.high (h : Pivot F a b c) (g : PivotGap F a b p t)
    (ax : F.Adj a x) (px : F.Adj p x) : cost F 4 c + t ≤ cost F 4 x := by
  linarith only [h.localMin p x ⟨g.adj,ax,px⟩,g.atMin]

theorem Pivot.high_credit (h : Pivot F a b c) (g : PivotGap F a b p t)
    (ax : F.Adj a x) (px : F.Adj p x) :
    t + (if x ∈ outNbr F b then 0 else cost F 4 c-cost F 4 b) ≤ pivotCredit F a b c x := by
  apply le_max_of_le_left
  by_cases bx : F.Adj b x
  · rw [if_pos ((mem_outNbr F).mpr bx),residual_third ax bx]
    linarith only [h.high g ax px]
  rw [if_neg (mt (mem_outNbr F).mp bx),residual_second ax bx]
  linarith only [h.high g ax px]


end Erdos917
