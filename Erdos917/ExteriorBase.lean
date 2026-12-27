import Erdos917.PrivateCap
import Erdos917.CombinedBatch

/-!
# The lower of the last two baseline costs for exterior witnesses

Outside the three shores and the common neighborhood, only the
third anchor can see both previous anchors. The finite reserve
pays for this single exception.
-/

namespace Erdos917
open Finset SimpleGraph
open scoped Classical

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {a b c i : V}
    {P A T X : Finset V} {p : V → V} {g : ℝ}

theorem GreedyTriangle.outside_second (h : GreedyTriangle F a b c)
    (sep : Disjoint (fourParts F a b c) P) :
    extraCost F P (cost F 4 b) ≤ exteriorFree F a b c := by
  let diff := cost F 4 c-cost F 4 a
  have one (x : V) (hx : x ∈ P) : cost F 4 x-cost F 4 b ≤
      residualCost F a b c x + if x = c then diff else 0 := by
    by_cases eq : x = c
    · subst x
      rw [if_pos rfl]
      unfold diff
      linarith only [h.residual_nonneg c,h.first b]
    rw [if_neg eq,add_zero]
    by_cases ax : F.Adj a x
    · have bx : ¬F.Adj b x := by
        intro bx
        apply Finset.disjoint_left.mp sep _ hx
        by_cases cx : F.Adj c x
        · exact mem_union_right _ (mem_common3.mpr ⟨ax,bx,cx⟩)
        exact mem_union_left _ (mem_union_right _ ((mem_shore F).mpr ⟨eq,cx,ax,bx⟩))
      exact (residual_second ax bx).symm.le
    rw [residual_first ax]
    linarith only [h.first b]
  have pay := sum_le_sum one
  rw [sum_add_distrib,sum_ite_eq' P c (fun _ => diff)] at pay
  unfold extraCost
  unfold diff at pay
  split at pay <;> linarith only [pay,h.exterior sep,h.first c]

theorem PrivateBatch.endpoint_budget (w : PrivateBatch G F i A T X p)
    (h : GreedyTriangle F a b c) (side : Chargeable F a b c i A)
    (choice : g = cost F 4 i ∨ g = cost F 4 b) :
    (∑ z ∈ X, cost F 4 z) + (∑ z ∈ X.image p, cost F 4 z) -
      X.card*(cost F 4 i+g) ≤ exteriorFree F a b c + extraCost F X (cost F 4 i) := by
  have out (x : V) (hx : x ∈ X.image p) :
      x ∉ fourParts F a b c ∧ cost F 4 x - cost F 4 i ≤ residualCost F a b c x := by
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact side.external _ (w.miss _ hy) (w.outside _ hy)
  have sep : Disjoint (fourParts F a b c) (X.image p) :=
    Finset.disjoint_left.mpr fun x hx hy => (out x hy).1 hx
  have bound : extraCost F (X.image p) g ≤ exteriorFree F a b c := by
    rcases choice with rfl | rfl
    · have pay := sum_le_sum (s := X.image p) fun x hx => (out x hx).2
      unfold extraCost
      linarith only [pay,h.exterior sep,h.first c]
    exact h.outside_second sep
  rw [extraCost_eq,card_image_iff.mpr w.inj] at bound
  rw [extraCost_eq]
  linarith only [bound]

end Erdos917