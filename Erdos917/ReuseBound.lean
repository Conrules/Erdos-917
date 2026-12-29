import Erdos917.ReuseSparse
import Erdos917.CrossingAbundance

/-!
# Sparse exceptions force a density loss for six-critical graphs
-/

namespace Erdos917.Reuse
open SimpleGraph Finset
open scoped Classical

open Draw Avoiding TraceFit EdgeRows Rooted

variable {V I : Type*} {G : SimpleGraph V} {X Y : Finset V}
  {P : V → V → Prop} {m k t : ℕ} {D : ℝ}


variable [Fintype V] {F : SimpleGraph V} {s : ℕ} {ε δ : ℝ}

/-- A single dense rectangle suffices for a global obstruction.
The two directed exception counts do not overlap at their starting vertex. -/
theorem sparse_rectangle (dis : Disjoint X Y) (ok : Crossing.Available G X Y)
    (fit : Fits G univ P s) (cap : TraceBound G univ k) (pos : 0 < D) (t : ℕ) :
    Avoiding.count X Y G.Adj * D^t ≤
      (2*(s:ℝ)*Fintype.card V + cost univ (missed G P)*D)*D^t +
        2*k*(Fintype.card V:ℝ)^(t+1) + 2*(Fintype.card V:ℝ)^2*(k:ℝ)^(t+1) := by
  have l := cap.mono (subset_univ X)
  have r := cap.mono (subset_univ Y)
  have h := combine ok (fit.mono (subset_univ X)) (fit.mono (subset_univ Y))
    (missed_routes G X Y P) (missed_routes G Y X P)
    (trace_residual l P) (trace_residual r P) l r pos t
  linarith only [h,mul_le_mul_of_nonneg_right (cost_union dis (missed G P))
    (show 0 ≤ D*D^t by positivity)]

theorem dense_block [DecidableRel F.Adj] (crit : EdgeCritical G 5) (le : F ≤ G)
    (he : 0 < ε) (eq : δ = (ε/18)^3/6)
    (size : 1 < δ*Fintype.card V)
    (dense : (1/4+ε)*(Fintype.card V:ℝ)^2 ≤ F.edgeFinset.card) :
    ∃ X Y, Disjoint X Y ∧ Crossing.Available G X Y ∧
      2*δ*(Fintype.card V:ℝ)^2 < Avoiding.count X Y F.Adj := by
  have np : 0 < (Fintype.card V:ℝ) := by
    by_contra! nonpos
    rw [le_antisymm nonpos (Nat.cast_nonneg _)] at size
    linarith only [size]
  have zero : ((0:ℕ):ℝ) ≤ δ*Fintype.card V := by push_cast; linarith only [size]
  have pos := (show 0 < ε*(Fintype.card V:ℝ)^3 by positivity).trans_le
    (Crossing.surviving_many crit le he eq size zero dense)
  obtain ⟨v,a,b,_,_,_,bad⟩ := Crossing.resistant_triangle pos
  obtain ⟨X,_,Y,_,h⟩ := Crossing.find_rectangle bad.1
    ⟨Subset.refl _,by simp⟩ ⟨Subset.refl _,by simp⟩
  exact ⟨X,Y,h⟩

theorem necessary [DecidableRel F.Adj] (crit : EdgeCritical G 5) (le : F ≤ G)
    (he : 0 < ε) (eq : δ = (ε/18)^3/6) (size : 1 < δ*Fintype.card V)
    (dense : (1/4+ε)*(Fintype.card V:ℝ)^2 ≤ F.edgeFinset.card)
    (fit : Fits G univ P s) (mb : MatchingBound G m)
    (pos : 0 < D) (t : ℕ) :
    2*δ*(Fintype.card V:ℝ)^2 * D^t <
      (2*(s:ℝ)*Fintype.card V + cost univ (missed G P)*D)*D^t +
        2*(30*(m:ℝ))*(Fintype.card V:ℝ)^(t+1) +
        2*(Fintype.card V:ℝ)^2*(30*(m:ℝ))^(t+1) := by
  obtain ⟨X,Y,dis,ok,large⟩ := dense_block crit le he eq size dense
  have low := mul_lt_mul_of_pos_right (large.trans_le (count_subgraph le X Y)) (pow_pos pos t)
  have high := sparse_rectangle dis ok fit (trace_of_matching crit mb _) pos t
  push_cast at high
  exact low.trans_le high

end Erdos917.Reuse
