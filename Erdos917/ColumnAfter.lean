import Erdos917.ColumnDenseBare
import Erdos917.ColumnDelete

/-!
# The residual witnesses can all avoid the same deletion set
-/

namespace Erdos917.ColumnElim
open Finset Module Submodule
open scoped Classical

open TraceFit Rooted Avoiding EdgeRows Crossing

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {X Y B : Finset V}
  {P Q : V → V → Prop} {r m k t : ℕ} {x y p q u : V}
  {L K E δ ε : ℝ}

def listed (B : Finset V) (p _ : V) : Prop := p ∈ B

omit [Fintype V] in
theorem remove_list (A B : Finset V) : Rooted.Trimmed A (A \ B) B.card := by
  refine ⟨sdiff_subset,card_le_card ?_⟩
  intro z hz
  obtain ⟨mem,miss⟩ := mem_sdiff.mp hz
  exact Classical.byContradiction fun h => miss (mem_sdiff.mpr ⟨mem,h⟩)

theorem after_corner (crit : EdgeCritical G 5)
    (low : MatchingBound (without G B) m)
    (le : F ≤ G) (bad : ¬ Small G F X Y B.card δ)
    (kp : 0 < k) (big : 8 ≤ (k:ℝ)*δ)
    (add : 2*((k:ℝ)+2)*B.card + 30*m + 30*m ≤ δ/2*Fintype.card V) :
    ∃ U ⊆ X \ B, ∃ W ⊆ Y \ B,
      DenseBare G U W (listed B) (listed B) B.card (30*m) (30*m) δ := by
  obtain ⟨U,hU,W,hW,dis,cover,gross⟩ :=
    find_rectangle bad (remove_list X B) (remove_list Y B)
  have lp : Fits G U (listed B) B.card := of_list B U G le_rfl
  have rp : Fits G W (listed B) B.card := of_list B W G le_rfl
  have lm : Residual G U (listed B) (30*m) :=
    of_matching crit low (fun _ hx => (mem_sdiff.mp (hU hx)).2)
  have rm : Residual G W (listed B) (30*m) :=
    of_matching crit low (fun _ hx => (mem_sdiff.mp (hW hx)).2)
  refine ⟨U,hU,W,hW,dis,cover,lp,rp,lm,rm,dense_residual cover lp rp lm rm kp big ?_
    (gross.trans_le (count_subgraph le _ _))⟩
  push_cast
  exact add

theorem after_excess [DecidableRel F.Adj] (crit : EdgeCritical G 5)
    (low : MatchingBound (without G B) m)
    (le : F ≤ G) (he : 0 < ε) (eq : δ = (ε/18)^3/6)
    (size : 1 < δ*Fintype.card V) (budget : (B.card:ℝ) ≤ δ*Fintype.card V)
    (kp : 0 < k) (big : 8 ≤ (k:ℝ)*δ)
    (add : 2*((k:ℝ)+2)*B.card + 30*m + 30*m ≤ δ/2*Fintype.card V)
    (dense : (1/4+ε)*(Fintype.card V:ℝ)^2 ≤ F.edgeFinset.card) :
    ∃ U ⊆ univ \ B, ∃ W ⊆ univ \ B,
      DenseBare G U W (listed B) (listed B) B.card (30*m) (30*m) δ := by
  have np : 0 < (Fintype.card V:ℝ) := by
    by_contra! nonpos
    rw [le_antisymm nonpos (Nat.cast_nonneg _)] at size
    linarith only [size]
  have h := surviving_many crit le he eq size budget dense
  have pos := (show 0 < ε*(Fintype.card V:ℝ)^3 by positivity).trans_le h
  obtain ⟨v,a,b,_,_,_,bad⟩ := resistant_triangle pos
  obtain ⟨U,hU,W,hW,z⟩ := after_corner crit low le bad.1 kp big add
  exact ⟨U,hU.trans (sdiff_subset_sdiff (subset_univ _) (Subset.refl _)),
    W,hW.trans (sdiff_subset_sdiff (subset_univ _) (Subset.refl _)),z⟩

end Erdos917.ColumnElim
