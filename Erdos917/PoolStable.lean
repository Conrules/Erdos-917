import Erdos917.PoolRank
import Erdos917.PriceDemand
import Erdos917.NeighborRows

/-!
# Independent sets obtained from the missing degree into a common pool
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {a b c x y : V}
    {A W X D U B I : Finset V} {α β d L R w t m T H p q : ℝ}

theorem pool_stable (crit : EdgeCritical G 5) (pair : Coupled G F) (le : F ≤ G)
    (rows : ∀ x ∈ U, F.Adj b x)
    (seen : ∀ z ∈ D, F.Adj b z) (floor : ∀ z ∈ D, d ≤ cost F 4 z)
    (price : w ≤ 2*(Fintype.card V+2)-2*cost F 4 b-2*α-d)
    (cheap : ∀ x ∈ U, cost F 4 x-α < t)
    (few : ∀ x ∈ U, (lackIn F D x : ℝ) < L)
    (size : 2*L < D.card) (paid : extraCost F D d ≤ (D.card-2*L)*(w-2*t)) :
    ∀ x ∈ U, ∀ y ∈ U, ¬G.Adj x y := by
  intro x hx y hy edge
  let C := (D.filter (F.Adj x)).filter (F.Adj y)
  have meet : (D.card:ℝ)-2*L ≤ C.card := by
    have raw := restricted_common F D x y
    change (D.card:ℝ)-_ ≤ C.card at raw
    linarith only [few x hx,few y hy,raw]
  have top := common_payment (α:=α) (β:=α) (r:=w) crit pair le
    (rows x hx) (rows y hy) edge seen floor (by linarith only [price]) (show (0:ℝ) ≤ 1 from zero_le_one)
  simp only [one_mul] at top
  let z := w-(cost F 4 x-α+(cost F 4 y-α))
  have cap : (D.card-2*L)*z ≤ extraCost F D d :=
    (mul_le_mul_of_nonneg_left (le_max_right (0:ℝ) z) (sub_nonneg.mpr size.le)).trans
      ((mul_le_mul_of_nonneg_right meet (le_max_left _ _)).trans top)
  have gt : w-2*t < z := by unfold z; linarith only [cheap x hx,cheap y hy]
  exact (not_lt.mpr (cap.trans paid)) (mul_lt_mul_of_pos_left gt (sub_pos.mpr size))

/-- A row with small excess and a positive remaining discount has small missing degree. -/
theorem pool_width (dis : Disjoint W D) (size : (W.card : ℝ) ≤ α)
    (base : α ≤ cost F 4 x) (cheap : cost F 4 x-α < t)
    (bill : RowPrice m (W.filter (F.Adj x)).card T (cost F 4 x-α) H)
    (pos : t < T) (cap : H ≤ (L-(α-W.card+m)-t)*(T-t)) :
    (lackIn F D x:ℝ) < L := by
  have deg := demand_cap F dis size base
  have lim : truncated F W D x ≤ ((W.filter (F.Adj x)).card:ℝ) := min_le_left _ _
  have row := bill (T-t) (sub_nonneg.mpr pos.le) (by linarith only [cheap])
  have le := le_of_mul_le_mul_right (row.trans cap) (sub_pos.mpr pos)
  linarith only [deg,lim,le,cheap]

end Erdos917
