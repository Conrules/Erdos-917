import Erdos917.SingleView
import Erdos917.ResidualCost

/-!
# A minimum-sum edge in a minimum-cost vertex neighborhood
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] {F : SimpleGraph V} {a b c x y p : V} {t : ℝ}

structure Pivot (F : SimpleGraph V) (a b c : V) : Prop extends AnchorTriple F a b c where
  first : ∀ x, cost F 4 a ≤ cost F 4 x
  order : cost F 4 b ≤ cost F 4 c
  localMin : ∀ x y, AnchorTriple F a x y → cost F 4 b + cost F 4 c ≤ cost F 4 x + cost F 4 y

theorem AnchorTriple.pivot (h : AnchorTriple F a b c) (first : ∀ x, cost F 4 a ≤ cost F 4 x) :
    ∃ p q, Pivot F a p q := by
  let T := (univ : Finset (V × V)).filter fun v => AnchorTriple F a v.1 v.2
  have ht : T.Nonempty := ⟨(b,c),mem_filter.mpr ⟨mem_univ _,h⟩⟩
  obtain ⟨⟨i,j⟩,mem,low⟩ := exists_min_image T (fun v => cost F 4 v.1 + cost F 4 v.2) ht
  have edge : AnchorTriple F a i j := (mem_filter.mp mem).2
  have best (x y : V) (p : AnchorTriple F a x y) :
      cost F 4 i + cost F 4 j ≤ cost F 4 x + cost F 4 y :=
    low (x,y) (mem_filter.mpr ⟨mem_univ _,p⟩)
  rcases le_total (cost F 4 i) (cost F 4 j) with ij|ji
  · exact ⟨i,j,edge,first,ij,best⟩
  refine ⟨j,i,edge.swap,first,ji,?_⟩
  intro x y p
  rw [add_comm (cost F 4 j)]
  exact best x y p

theorem exists_pivot (F : SimpleGraph V) (pos : 0 < (Fintype.card V : ℝ))
    (low : totalCost F 4 < 0.5 * (Fintype.card V : ℝ)^2) : ∃ a b c, Pivot F a b c := by
  obtain ⟨a,b,c,h⟩ := greedy_triangle F pos low
  exact ⟨a,h.toAnchorTriple.pivot h.first⟩

theorem Pivot.third (h : Pivot F a b c) (ax : F.Adj a x) (bx : F.Adj b x) :
    cost F 4 c ≤ cost F 4 x :=
  le_of_add_le_add_left (h.localMin b x ⟨h.ab,ax,bx⟩)

theorem Pivot.second (h : Pivot F a b c) (ax : F.Adj a x) (cx : F.Adj c x) :
    cost F 4 b ≤ cost F 4 x :=
  le_of_add_le_add_right (h.localMin x c ⟨ax,h.ac,cx.symm⟩)

theorem Pivot.edge (h : Pivot F a b c) (ax : F.Adj a x) (ay : F.Adj a y) (xy : F.Adj x y) :
    cost F 4 c - cost F 4 b ≤ (cost F 4 x - cost F 4 b) + (cost F 4 y - cost F 4 b) := by
  linarith only [h.localMin x y ⟨ax,ay,xy⟩]

theorem Pivot.negative (h : Pivot F a b c) (neg : residualCost F a b c x < 0) :
    x ∈ singleView F a b c ∧ residualCost F a b c x = cost F 4 x - cost F 4 b := by
  by_cases ax : F.Adj a x
  · by_cases bx : F.Adj b x
    · rw [residual_third ax bx] at neg
      exact (not_lt.mpr (sub_nonneg.mpr (h.third ax bx)) neg).elim
    have eq := residual_second (c:=c) ax bx
    refine ⟨mem_singleView.mpr ⟨ax,bx,?_⟩,eq⟩
    intro cx
    exact not_lt.mpr (sub_nonneg.mpr (h.second ax cx)) (eq ▸ neg)
  rw [residual_first ax] at neg
  exact (not_lt.mpr (sub_nonneg.mpr (h.first x)) neg).elim


end Erdos917
