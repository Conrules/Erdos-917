import Erdos917.NeighborRows
import Erdos917.RateSplit

/-!
# A rectangle of width equal to the maximum independent set
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

open Accounts

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {a b c : V}
    {A X : Finset V} {m i q τ : ℕ} {u D H T M : ℝ}

omit [Fintype V] in
theorem row_rectangle (F : SimpleGraph V) (e : V → ℝ)
    (hm : m ≤ A.card) (left : 0 ≤ D)
    (non : ∀ x ∈ X, 0 ≤ e x) (total : ∑ x ∈ X, e x ≤ H)
    (bill : ∀ x ∈ X, RowPrice m (A.filter (F.Adj x)).card T (e x) D)
    (miss : (holes F A X:ℝ) ≤ M) :
    RectangleBound M (A.card-m) X.card D H T := by
  let w : ℝ := A.card - m
  let f (x : V) := ((A.filter (F.Adj x)).card:ℝ) - m
  have pw : 0 ≤ w := sub_nonneg.mpr (Nat.cast_le.mpr hm)
  have right : 0 ≤ H := (sum_nonneg non).trans total
  have bound (x : V) : f x ≤ w :=
    sub_le_sub (Nat.cast_le.mpr (card_filter_le _ _)) le_rfl
  have each (x) (hx : x ∈ X) : T*max 0 (f x) ≤ D+w*e x :=
    (bill x hx).cap left (non x hx) pw (bound x) le_rfl
  have full : ∑ x ∈ X, max 0 (f x) ≤ w*X.card := by
    rw [mul_comm,← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun x _ => max_le pw (bound x)
  have cost := sum_le_sum each
  rw [← mul_sum,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul] at cost
  have holes_each (x) : w ≤ max 0 (f x) + (lackIn F A x:ℝ) := by
    have eq : ((A.filter (F.Adj x)).card:ℝ) + lackIn F A x = A.card := by
      exact_mod_cast card_filter_add_card_filter_not (s:=A) (F.Adj x)
    have le := le_max_right (0:ℝ) (f x)
    unfold f at le
    unfold w
    linarith only [eq,le]
  have sum := sum_le_sum (s:=X) (fun x _ => holes_each x)
  rw [sum_const,nsmul_eq_mul,sum_add_distrib,← Nat.cast_sum] at sum
  change (X.card:ℝ) * w ≤ (∑ x ∈ X, max 0 (f x)) + (holes F X A:ℝ) at sum
  rw [holes_reverse] at miss
  intro k l hk hl
  have pay := RowPrice.tangent pw (Nat.cast_nonneg _) left right full
    (cost.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left total pw))) hk hl
  apply pay.trans
  exact add_le_add (mul_le_mul_of_nonneg_left
    (by change _ ≤ _-w*X.card; linarith only [sum,miss]) (by positivity)) le_rfl

theorem ShoreData.saved_rectangle (s : ShoreData G F a (shore F a b c) m i q)
    (p : AnchorTriple F a b c) (crit : EdgeCritical G 5)
    (scr : Screened G F) (rate : TriangleRate F τ) (min : ∀ v, u ≤ cost F 4 v)
    (floor : ∀ v ∈ shore F a b c, cost F 4 a ≤ cost F 4 v)
    (other : ∀ v ∈ X, cost F 4 a ≤ cost F 4 v)
    (see : ∀ v ∈ X, F.Adj b v)
    (budget : extraCost F X (cost F 4 a) ≤ H)
    (miss : (holes F (shore F a b c) X:ℝ) ≤ M) :
    RectangleBound M ((shore F a b c).card-m) X.card
      (extraCost F (shore F a b c) (cost F 4 a) - m*pairPrice F a b c) H
      (u+(τ:ℝ)/1000 * (Fintype.card V+2)-2*cost F 4 a-cost F 4 b) := by
  have size := s.size
  exact row_rectangle F (fun x => cost F 4 x - cost F 4 a)
    (by omega) (sub_nonneg.mpr (s.marked p crit scr.toCoupled scr.le floor))
    (fun x hx => sub_nonneg.mpr (other x hx)) budget
    (fun x hx => s.neighbor_price p crit scr rate min floor (see x hx)) miss

end Erdos917
