import Erdos917.AbsentTangent
import Erdos917.PivotWindow
import Erdos917.WeightedArcs

/-!
# An internal edge estimate using the cost on the other side of the neighborhood
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {a b c x y z : V} {P S T : ℝ}
    {r k : ℝ} {A : Finset V}

theorem Pivot.absent_eq (h : Pivot F a b c) :
    extraCost F (absent F a) (cost F 4 a) = pivotMass F a b c (absent F a) := by
  apply sum_congr rfl
  intro w hw
  rw [pivotCredit,residual_first ((mem_absent F).mp hw),max_eq_left (sub_nonneg.mpr (h.first w))]

theorem Pivot.price_four (h : Pivot F a b c) (crit : EdgeCritical G 5)
    (pair : Coupled G F) (le : F ≤ G)
    (pos : 0 < 2*((Fintype.card V : ℝ)+2)-3*cost F 4 a+10*r)
    (bill : 3*pivotMass F a b c (absent F a)+5*r^2 ≤
      (2*((Fintype.card V : ℝ)+2)-3*cost F 4 a+10*r)*(5*((Fintype.card V : ℝ)+2)-3*S))
    (ax : F.Adj a x) (ay : F.Adj a y) (az : F.Adj a z)
    (xy : F.Adj x y) (xz : F.Adj x z) (yz : F.Adj y z) :
    S ≤ cost F 4 a + cost F 4 x + cost F 4 y + cost F 4 z := by
  have tri : AnchorTriple F a x y := ⟨ax,ay,xy⟩
  rw [← h.absent_eq] at bill
  exact tri.absent_floor crit pair le (fun w _ => h.first w)
    (mem_common3.mpr ⟨az,xz,yz⟩) pos bill

theorem window_credit (hx : x ∈ outNbr F a \ outNbr F b) :
    cost F 4 x - cost F 4 b ≤ pivotCredit F a b c x := by
  simp only [mem_sdiff,mem_outNbr] at hx
  rw [pivotCredit,residual_second hx.1 hx.2]
  exact le_max_left _ _

theorem Pivot.tangent (h : Pivot F a b c) (crit : EdgeCritical G 5)
    (pair : Coupled G F) (le : F ≤ G) (inc : A ⊆ outNbr F a \ outNbr F b)
    (pos : 0 < 2*((Fintype.card V : ℝ)+2)-3*cost F 4 a+10*r)
    (bill : 3*pivotMass F a b c (absent F a)+5*r^2 ≤
      (2*((Fintype.card V : ℝ)+2)-3*cost F 4 a+10*r)*(5*((Fintype.card V : ℝ)+2)-3*S))
    (hk : 0 ≤ k) (edge : T ≤ cost F 4 c - cost F 4 b)
    (room : k*T+A.card ≤ k*(S-cost F 4 a-3*cost F 4 b)) :
    2*internalArcs F A ≤ 4*k*pivotMass F a b c A+((A.card : ℝ)-k*T)^2 := by
  have see (v) (hv : v ∈ A) : F.Adj a v := (mem_outNbr F).mp (mem_sdiff.mp (inc hv)).1
  refine neighborhood_charge crit pair le see (fun _ _ => le_max_right _ _) hk
    (fun x hx y hy xy => edge.trans (h.edge_credit (inc hx) (inc hy) xy)) ?_
  intro x hx y hy z hz xy xz yz
  refine room.trans (mul_le_mul_of_nonneg_left ?_ hk)
  linarith only [h.price_four crit pair le pos bill (see x hx) (see y hy) (see z hz) xy xz yz,
    window_credit (c:=c) (inc hx),window_credit (c:=c) (inc hy),window_credit (c:=c) (inc hz)]


end Erdos917
