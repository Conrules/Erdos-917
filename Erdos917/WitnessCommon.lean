import Erdos917.UnionSelect
import Erdos917.ShiftScalar
import Erdos917.BatchPrice

/-!
# A marked edge pays on every common neighbor of its endpoints
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {a b c x y : V}
    {A T X D P : Finset V} {p : V → V} {α β d k t h L H r : ℝ}

omit [Fintype V] in
theorem restricted_common (F : SimpleGraph V) (D : Finset V) (x y : V) :
    (D.card:ℝ) - (lackIn F D x + (lackIn F D y:ℝ)) ≤
      ((D.filter (F.Adj x)).filter (F.Adj y)).card := by
  let Q := D.filter (F.Adj x)
  have sx : Q.card + lackIn F D x = D.card :=
    card_filter_add_card_filter_not (F.Adj x)
  have sy : (Q.filter (F.Adj y)).card + lackIn F Q y = Q.card :=
    card_filter_add_card_filter_not (F.Adj y)
  have sy' : lackIn F Q y ≤ lackIn F D y :=
    card_le_card (filter_subset_filter _ (filter_subset _ _))
  have sum : D.card ≤ (Q.filter (F.Adj y)).card + (lackIn F D x + lackIn F D y) := by omega
  exact sub_le_iff_le_add.mpr (by exact_mod_cast sum)

theorem common_payment (crit : EdgeCritical G 5) (pair : Coupled G F) (le : F ≤ G)
    (bx : F.Adj b x) (by' : F.Adj b y) (edge : G.Adj x y)
    (seen : ∀ z ∈ D, F.Adj b z) (floor : ∀ z ∈ D, d ≤ cost F 4 z)
    (price : r ≤ 2*(Fintype.card V+2)-2*cost F 4 b-α-β-d)
    (hk : 0 ≤ k) :
    let e := cost F 4 x-α+(cost F 4 y-β)
    (((D.filter (F.Adj x)).filter (F.Adj y)).card:ℝ)*max 0 (k*(r-e)) ≤
      k*extraCost F D d := by
  intro e
  let C := (D.filter (F.Adj x)).filter (F.Adj y)
  have sub : C ⊆ D := (filter_subset _ _).trans (filter_subset _ _)
  rw [← nsmul_eq_mul,← sum_const,extraCost,mul_sum]
  refine (sum_le_sum ?_).trans (sum_le_sum_of_subset_of_nonneg sub
    fun z hz _ => mul_nonneg hk (sub_nonneg.mpr (floor z hz)))
  intro z hz
  obtain ⟨hx,yz⟩ := mem_filter.mp hz
  obtain ⟨hd,xz⟩ := mem_filter.mp hx
  apply max_le (mul_nonneg hk (sub_nonneg.mpr (floor z hd)))
  have bill := marked_cost crit pair le (seen z hd) bx xz.symm by' yz.symm edge
  apply mul_le_mul_of_nonneg_left _ hk
  unfold e
  linarith only [bill,price]

theorem common_tangent (crit : EdgeCritical G 5) (pair : Coupled G F) (le : F ≤ G)
    (bx : F.Adj b x) (by' : F.Adj b y) (edge : G.Adj x y)
    (seen : ∀ z ∈ D, F.Adj b z) (floor : ∀ z ∈ D, d ≤ cost F 4 z)
    (price : r ≤ 2*(Fintype.card V+2)-2*cost F 4 b-α-β-d)
    (hx : α ≤ cost F 4 x) (hy : β ≤ cost F 4 y) (hk : 0 ≤ k) (ht : 0 ≤ t) (hh : 0 ≤ h) :
    let e := cost F 4 x-α+(cost F 4 y-β)
    let s := (lackIn F D x:ℝ)+lackIn F D y+k*e
    2*t*h*(D.card+k*r-2*s) ≤ t^2*((D.card-k*r)^2+4*k*extraCost F D d)+h^2 := by
  intro e s
  have pay := common_payment crit pair le bx by' edge seen floor price hk
  have pos : 0 ≤ e := add_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)
  have lx : (D.card:ℝ)-s ≤ ((D.filter (F.Adj x)).filter (F.Adj y)).card := by
    unfold s
    linarith only [restricted_common F D x y,mul_nonneg hk pos]
  have ly : k*r-s ≤ max 0 (k*(r-e)) := by
    unfold s
    linarith only [le_max_right 0 (k*(r-e)),Nat.cast_nonneg (α:=ℝ) (lackIn F D x),
      Nat.cast_nonneg (α:=ℝ) (lackIn F D y)]
  linarith only [rank_tangent (Nat.cast_nonneg _) (le_max_left _ _) lx ly pay ht hh]

end Erdos917
