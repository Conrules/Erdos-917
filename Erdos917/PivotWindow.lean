import Erdos917.PivotBudget

/-!
# Edges inside the part of the neighborhood missing the second vertex
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] {F : SimpleGraph V} {a b c x y p : V} {t : ℝ}
    {A B : Finset V} {k l : ℝ}

theorem Pivot.edge_credit (h : Pivot F a b c)
    (hx : x ∈ outNbr F a \ outNbr F b) (hy : y ∈ outNbr F a \ outNbr F b) (xy : F.Adj x y) :
    cost F 4 c-cost F 4 b ≤ pivotCredit F a b c x + pivotCredit F a b c y := by
  simp only [mem_sdiff,mem_outNbr] at hx hy
  unfold pivotCredit
  refine le_trans ?_ (add_le_add (le_max_left _ _) (le_max_left _ _))
  rw [residual_second hx.1 hx.2,residual_second hy.1 hy.2]
  exact h.edge hx.1 hy.1 xy

theorem Pivot.rectangle (h : Pivot F a b c) (left : A ⊆ outNbr F a \ outNbr F b)
    (right : B ⊆ outNbr F a \ outNbr F b) :
    (cost F 4 c-cost F 4 b)*((A.card : ℝ)*B.card-holes F A B) ≤
      B.card*pivotMass F a b c A+A.card*pivotMass F a b c B :=
  holes_edge_price F A B _ _ _ (fun _ _ => le_max_right _ _) (fun _ _ => le_max_right _ _)
    fun _ hx _ hy xy => h.edge_credit (left hx) (right hy) xy

theorem Pivot.rectangle_square (h : Pivot F a b c) (left : A ⊆ outNbr F a \ outNbr F b)
    (right : B ⊆ outNbr F a \ outNbr F b) (hk : 0 ≤ k) (hl : 0 ≤ l) :
    0 ≤ 4*k*l*((holes F A B : ℝ)+k*pivotMass F a b c A+l*pivotMass F a b c B-
      (A.card : ℝ)*B.card) +
      (k*A.card+l*B.card-k*l*(cost F 4 c-cost F 4 b))^2 :=
  priced_rectangle (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (sum_nonneg fun _ _ => le_max_right _ _) (sum_nonneg fun _ _ => le_max_right _ _)
    hk hl (Nat.cast_nonneg _) (h.rectangle left right)

theorem Pivot.window (h : Pivot F a b c) (inc : A ⊆ outNbr F a \ outNbr F b) :
    (cost F 4 c-cost F 4 b)*internalArcs F A ≤ 2*A.card*pivotMass F a b c A := by
  have e := h.rectangle inc inc
  unfold internalArcs
  linarith only [e]


end Erdos917
