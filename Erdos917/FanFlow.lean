import Erdos917.FanMarked
import Erdos917.AugmentedDemand

/-!
# Use the higher price without increasing the row demand
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {a b c x y : V}
    {A B C D Q P W R I J X : Finset V} {i j k : ℕ} {Z H T L M s t α β r w d u : ℝ}

set_option maxHeartbeats 1400000 in
theorem ShoreData.fan_flow {m i' k' τ : ℕ} {p q v : ℝ}
    (h : ShoreData G F a (shore F a b c) m i' k')
    (data : ShoreData G F b (shore F b a c) j i k)
    (tr : AnchorTriple F a b c) (crit : EdgeCritical G 5) (scr : Screened G F)
    (rate : TriangleRate F τ) (minimum : ∀ x, u ≤ cost F 4 x)
    (floor : ∀ x ∈ shore F a b c ∪ X, cost F 4 a ≤ cost F 4 x)
    (seen : ∀ x ∈ X, F.Adj b x)
    (dis : Disjoint (shore F a b c) X) (dw : Disjoint (shore F a b c ∪ X) D)
    (fit : ((shore F a b c ∪ X).card:ℝ) ≤ cost F 4 a)
    (step : FanStep F (shore F b a c) (shore F a b c ∪ X) T t)
    (hr : 0 ≤ r) (one : w ≤ T-2*cost F 4 a)
    (two : w ≤ u+(τ:ℝ)/1000*(Fintype.card V+2)-2*cost F 4 a-cost F 4 b+r*t)
    (three : 2*w ≤ 1.6*(Fintype.card V+2)-cost F 4 b-3*cost F 4 a)
    (limit : w ≤ cost F 4 c-cost F 4 a) (budget : extraCost F X (cost F 4 a) ≤ H) :
    let A := shore F a b c
    let B := shore F b a c
    let U := extraCost F A (cost F 4 a)+r*holes F A B-m*(pairPrice F a b c+r*k)
    RowShare w U (Fintype.card V+2) p → RowShare w (H+r*holes F X B) X.card q →
    (holes F X D : ℝ) ≤ (1-v)^2*H+(X.card-q)*(v^2*w+cost F 4 a-(A ∪ X).card+m)+
      X.card*p+(X.card-q+(D.card:ℝ))*q := by
  intro A B U left right
  have rows (x) (hx : x ∈ A ∪ X) : F.Adj b x := by
    rcases mem_union.mp hx with ha|hx
    · exact ((mem_shore F).mp ha).2.2.1
    exact seen x hx
  have base (x) (hx : x ∈ A ∪ X) (y) (hy : y ∈ A ∪ X) (xy : F.Adj x y) :
      u+(τ:ℝ)/1000*(Fintype.card V+2)-2*cost F 4 a-cost F 4 b ≤
        cost F 4 x-cost F 4 a+(cost F 4 y-cost F 4 a) := by
    have tri : AnchorTriple F b x y := ⟨rows x hx,rows y hy,xy⟩
    linarith only [rate tri minimum]
  have val := step.prices crit scr rows floor base hr one two three
  let e := fanExcess F B (cost F 4 a) r
  have bill (x) (hx : x ∈ X) : RowPrice m (A.filter (F.Adj x)).card w (e x) U :=
    h.fan_row data tr crit scr (fun y hy => floor _ (mem_union_left _ hy)) hr (seen _ hx)
      limit (fun y hy xy => val.edge _ (mem_union_right _ hx) _ (mem_union_left _ hy) xy)
  have fee : ∑ x ∈ X, e x ≤ H+r*holes F X B := by
    unfold e
    rw [fanExcess_sum]
    exact add_le_add_left budget _
  have prices : Concentration.Prices F e X w w := by
    have keep (x) (hx : x ∈ X) : x ∈ A ∪ X := mem_union_right _ hx
    exact ⟨fun x hx => val.non x (keep x hx),
      fun x hx y hy => val.edge x (keep x hx) y (keep y hy),
      fun x hx y hy z hz => val.triple x (keep x hx) y (keep y hy) z (keep z hz),
      fun x hx y hy z hz u hu => val.forbid x (keep x hx) y (keep y hy) z (keep z hz) u (keep u hu)⟩
  have len : (A.card:ℝ) ≤ Fintype.card V+2 :=
    (Nat.cast_le.mpr (card_le_univ A)).trans (le_add_of_nonneg_right (by norm_num))
  exact augmented_demand F dis dw fit (fun x hx => floor x (mem_union_right _ hx))
    (fun x _ => fanExcess_le hr _ _ _ x) prices fee bill budget (Nat.cast_nonneg _) len left right v

end Erdos917
