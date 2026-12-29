import Erdos917.WeightedDemand
import Erdos917.ShareLocal

/-!
# Cost and degree savings on a triangle with a marked shore
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {a b c : V} {u H p r : ℝ}
    {m i q τ : ℕ}

set_option maxHeartbeats 900000 in
theorem ShoreData.weighted_flow (s : ShoreData G F a (shore F a b c) m i q)
    (t : AnchorTriple F a b c) (crit : EdgeCritical G 5) (scr : Screened G F)
    (rate : TriangleRate F τ) (lim : τ ≤ 800)
    (minimum : ∀ x, u ≤ cost F 4 x)
    (floor : ∀ x ∈ shore F a b c, cost F 4 a ≤ cost F 4 x)
    (other : ∀ x ∈ singleView F b c a, cost F 4 a ≤ cost F 4 x)
    (budget : extraCost F (singleView F b c a) (cost F 4 a) ≤ H)
    (left : RowShare (u+(τ : ℝ)/1000*(Fintype.card V+2)-2*cost F 4 a-cost F 4 b)
      (extraCost F (shore F a b c) (cost F 4 a)-m*pairPrice F a b c) (Fintype.card V+2) p)
    (right : RowShare (u+(τ : ℝ)/1000*(Fintype.card V+2)-2*cost F 4 a-cost F 4 b)
      H (singleView F b c a).card r)
    (l : ℝ) :
    let X := singleView F b c a
    let A := shore F a b c
    let D := shore F c a b
    let T := u+(τ : ℝ)/1000*(Fintype.card V+2)-2*cost F 4 a-cost F 4 b
    (holes F X D : ℝ) ≤ (1-l)^2*H+(X.card-r)*(l^2*T+cost F 4 a-(A.card+(X.card:ℝ))+m)+
      X.card*p+(X.card-r+(D.card:ℝ))*r := by
  intro X A D T
  have dis : Disjoint A X := by
    simp only [A,X,Finset.disjoint_left,mem_shore,mem_singleView]
    tauto
  have dw : Disjoint D (A ∪ X) := by
    simp only [D,A,X,Finset.disjoint_left,mem_union,mem_shore,mem_singleView]
    tauto
  have sub : A ∪ X ⊆ absent F a := by
    simp only [A,X,Finset.subset_iff,mem_union,mem_absent,mem_shore,mem_singleView]
    tauto
  have fit : ((A ∪ X).card : ℝ) ≤ cost F 4 a :=
    (Nat.cast_le.mpr (card_le_card sub)).trans (le_add_of_nonneg_right (by norm_num))
  have adj (x) (hx : x ∈ X) : F.Adj b x := (mem_singleView.mp hx).1
  have price := rate.prices lim crit scr.toCoupled scr.le minimum (minimum a)
    other adj (le_refl T)
  have one (x) (hx : x ∈ X) :
      RowPrice m (A.filter (F.Adj x)).card T (cost F 4 x-cost F 4 a)
        (extraCost F A (cost F 4 a)-m*pairPrice F a b c) :=
    s.neighbor_price t crit scr rate minimum floor (adj x hx)
  have sz : (A.card : ℝ) ≤ Fintype.card V+2 :=
    (Nat.cast_le.mpr (card_le_univ A)).trans (le_add_of_nonneg_right (by norm_num))
  have raw := weighted_demand F dis dw.symm fit price one budget (Nat.cast_nonneg _) sz left right l
  rw [card_union_of_disjoint dis,Nat.cast_add] at raw
  exact raw

end Erdos917
