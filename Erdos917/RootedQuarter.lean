import Erdos917.RootedStability

/-!
# An explicit quarter bound allowing exceptional neighbors
-/

namespace Erdos917.Rooted
open Finset SimpleGraph EdgeRows
open scoped Classical

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} [DecidableRel F.Adj]
  {H : Finset V} {v : V} {m : ℕ} {ε : ℝ}

theorem cubic_fit (H : Finset V) (small : (m:ℝ)^2+m+2 ≤ ε^3*Fintype.card V) :
    ((m:ℝ)^2+m+2)*(H.card : ℝ)^2 ≤ (ε*Fintype.card V)^3 := by
  have sz : (H.card : ℝ) ≤ Fintype.card V := Nat.cast_le.mpr (card_le_univ _)
  calc
    _ ≤ ((m:ℝ)^2+m+2)*(Fintype.card V : ℝ)^2 := by
      gcongr
    _ ≤ ε^3*Fintype.card V*(Fintype.card V : ℝ)^2 :=
      mul_le_mul_of_nonneg_right small (sq_nonneg _)
    _ = _ := by ring

theorem quarter (crit : EdgeCritical G 5) (le : F ≤ G)
    (sub : H ⊆ outNbr G v)
    (cap : ∀ u ∉ H, ((outNbr F u).card : ℝ) ≤ H.card + ε*Fintype.card V)
    (small : ∀ y ∈ H, TraceBound G (within G H y) m)
    (pos : 0 < ε) (fit : (m:ℝ)^2+m+2 ≤ ε^3*Fintype.card V) :
    let n := (Fintype.card V : ℝ)
    let h := (H.card : ℝ)
    (F.edgeFinset.card : ℝ)+(h-n/2)^2 ≤ (1/4+ε/2)*n^2 ∧
    edits F H (univ \ H) + 3*(F.edgeFinset.card : ℝ)+3*(h-n/2)^2 ≤
      (3/4+2*ε)*n^2 := by
  dsimp only
  have dis : Disjoint H (univ \ H) := disjoint_left.mpr fun _ hu h => (mem_sdiff.mp h).2 hu
  have full : H ∪ (univ \ H) = univ := union_sdiff_of_subset (subset_univ _)
  have avg := degreeSum_le (F:=F) (B:=univ \ H) (H:=H) (t:=ε*Fintype.card V)
    (fun u hu => cap u (mem_sdiff.mp hu).2)
  have np : 0 < (Fintype.card V : ℝ) := by
    let : Nonempty V := ⟨v⟩
    exact Nat.cast_pos.mpr Fintype.card_pos
  obtain ⟨ex,ey⟩ := local_stability crit le dis full avg sub small (mul_pos pos np)
    (cubic_fit _ fit)
  have eq := congrArg (fun x : ℝ => x * (ε*Fintype.card V)) (parts_size dis full)
  constructor
  · linarith only [ex,eq]
  linarith only [ey,eq]

theorem near_quarter (crit : EdgeCritical G 5) (le : F ≤ G)
    (sub : H ⊆ outNbr G v)
    (cap : ∀ u ∉ H, ((outNbr F u).card : ℝ) ≤ H.card + ε*Fintype.card V)
    (small : ∀ y ∈ H, TraceBound G (within G H y) m)
    (pos : 0 < ε) (fit : (m:ℝ)^2+m+2 ≤ ε^3*Fintype.card V)
    (dense : (1/4-ε)*(Fintype.card V : ℝ)^2 ≤ F.edgeFinset.card) :
    edits F H (univ \ H) + 3*((H.card : ℝ)-(Fintype.card V : ℝ)/2)^2 ≤
      5*ε*(Fintype.card V : ℝ)^2 := by
  linarith only [(quarter crit le sub cap small pos fit).2,dense]

end Erdos917.Rooted
