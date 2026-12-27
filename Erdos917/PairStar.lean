import Erdos917.RowCluster
import Erdos917.PairSelection
import Erdos917.DemandShore
import Erdos917.DegreeEstimates

/-!
# Private witnesses and their targets in a single neighborhood

The price r can be any lower bound for edges in the merged class.
The multiplier k for the reserve on the third shore may be less than
one when the marked-edge inequality has enough slack.
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] {F G : SimpleGraph V} {a b c : V}
    {m i q τ : ℕ} {u H r k : ℝ}

theorem ShoreData.paired_tangent (s : ShoreData G F a (shore F a b c) m i q)
    (t : AnchorTriple F a b c) (crit : EdgeCritical G 5) (pair : Coupled G F)
    (le : F ≤ G) (rate : TriangleRate F τ) (lim : τ ≤ 800)
    (minimum : ∀ x, u ≤ cost F 4 x)
    (floor : ∀ x ∈ shore F a b c, cost F 4 a ≤ cost F 4 x)
    (other : ∀ x ∈ singleView F b c a, cost F 4 a ≤ cost F 4 x)
    (third : ∀ x ∈ shore F c a b, cost F 4 c ≤ cost F 4 x)
    (budget : extraCost F (singleView F b c a) (cost F 4 a) ≤ H)
    (price : r ≤ u+(τ : ℝ)/1000*(Fintype.card V+2)-2*cost F 4 a-cost F 4 b)
    (hk : 0 ≤ k) (top : k ≤ 3)
    (fit : 3*r ≤ k*(3*pairPrice F a b c-2*r)) :
    let h := ((shore F a b c).card : ℝ)-q-m-(overlap F a b+5 : ℝ)
    let d := 2*((shore F a b c).card : ℝ)+(singleView F b c a).card+
      (shore F c a b).card-2*cost F 4 a-3*m
    let R := extraCost F (shore F a b c) (cost F 4 a)-m*pairPrice F a b c+
      H+k*extraCost F (shore F c a b) (cost F 4 c)
    ∀ j l y : ℝ, 0 ≤ j → 0 ≤ l → y ≤ d →
      0 ≤ j*(4*R+3*(r-y)^2-4*r*h)+(l-j*r-h)^2 := by
  intro h d R j l y hj hl hy
  let A := shore F a b c
  let B := singleView F b c a
  let D := shore F c a b
  have pos : 0 ≤ R := add_nonneg (add_nonneg (s.remaining t crit pair le floor)
    ((sum_nonneg fun x hx => sub_nonneg.mpr (other x hx)).trans budget))
    (mul_nonneg hk (sum_nonneg fun x hx => sub_nonneg.mpr (third x hx)))
  refine witness_price_tangent pos ?_ hj hl
  intro hr
  by_cases big : 0 < h
  case neg =>
    exact (mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ 4*r)
      (not_lt.mp big)).trans (by positivity)
  obtain ⟨I,U,T,X,E,p,stable,small,w,sub,targets,dest,keep,nI,nU,costU⟩ :=
    s.pair_selection t crit pair le floor big
  have sep : Disjoint A B := by
    simp only [A,B,Finset.disjoint_left,mem_shore,mem_singleView]
    tauto
  have out : Disjoint (A ∪ B) D := by
    simp only [A,B,D,Finset.disjoint_left,mem_union,mem_shore,mem_singleView]
    tauto
  have center (z : V) (hz : z ∈ I ∪ B) : F.Adj b z := by
    rcases mem_union.mp hz with hi | hb
    · exact ((mem_shore F).mp (stable.sub hi)).2.2.1
    exact (mem_singleView.mp hb).1
  have see (z : V) (hz : z ∈ D) : F.Adj b z := ((mem_shore F).mp hz).2.2.2
  have base (z : V) (hz : z ∈ U ∪ B) : cost F 4 a ≤ cost F 4 z :=
    (mem_union.mp hz).elim (fun hu => floor z (stable.sub (small hu))) (other z)
  have val := rate.prices lim crit pair le minimum (minimum a) base
    (fun z hz => center z (union_subset_union small (Subset.refl _) hz)) price
  have fit' : 3*r ≤ k*(3*(2*(Fintype.card V+2 : ℝ)-
      2*cost F 4 b-2*cost F 4 a-cost F 4 c)-2*r) := by
    unfold pairPrice at fit
    linarith only [fit]
  have low : y ≤ (D.card : ℝ)+I.card+U.card+B.card-2*cost F 4 a := by
    unfold d at hy
    unfold D B
    linarith only [hy,nI,nU]
  have pay := Demand.cluster w crit pair le stable.ind sub targets dest small
    (sep.mono_left stable.sub) (out.mono_left (union_subset_union stable.sub (Subset.refl _)))
    center see third val hr hk top fit' keep low
  exact pay.trans (add_le_add
    (mul_le_mul_of_nonneg_left (add_le_add (add_le_add costU budget) le_rfl) (by norm_num)) le_rfl)

end Erdos917