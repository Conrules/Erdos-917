import Erdos917.FitAbundance
import Erdos917.LinkAbundance

/-!
# Local block ranks and the quarter bound
-/

namespace Erdos917.TraceFit
open Finset SimpleGraph Submodule Module
open scoped Classical

open EdgeRows Rooted

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {t : ℕ} {δ ε : ℝ}


/-- The new obstruction includes all the old private-selection tests. -/
theorem Resistant.old {v a b : V} (h : Resistant G F t δ v a b) :
    Avoiding.Resistant G F t δ v a b :=
  ⟨fun p => h.1 (cheap_of_pair p),fun p => h.2.1 (cheap_of_pair p),
    fun p => h.2.2 (cheap_of_pair p)⟩

theorem Resistant.rank_pair {v a b : V} (h : Resistant G F t δ v a b) (pos : 0 ≤ δ) :
    ¬ (Fits G (link F v b) (fun _ _ => True) t ∧ Fits G (link F v a) (fun _ _ => True) t) :=
  fun p => h.1 (cheap_of_fits p.1 p.2 pos)

theorem sparse [DecidableRel F.Adj]
    (crit : EdgeCritical G 5) (le : F ≤ G)
    (he : 0 < ε) (eq : δ = (ε/18)^3/8)
    (size : 1 < δ*Fintype.card V) (budget : (t:ℝ) ≤ δ*Fintype.card V)
    (few : triangleSum F (survivors G F t (δ^2*Fintype.card V)) < ε*(Fintype.card V:ℝ)^3) :
    (F.edgeFinset.card:ℝ) < (1/4+ε)*(Fintype.card V:ℝ)^2 := by
  by_contra! dense
  exact not_le.mpr few (surviving_many crit le he eq size budget dense)

theorem global_bound [DecidableRel G.Adj]
    (crit : EdgeCritical G 5) (h : Fits G univ (fun _ _ => True) t)
    (he : 0 < ε) (eq : δ = (ε/18)^3/8)
    (size : 1 < δ*Fintype.card V) (budget : (t:ℝ) ≤ δ*Fintype.card V) :
    (G.edgeFinset.card:ℝ) < (1/4+ε)*(Fintype.card V:ℝ)^2 := by
  by_contra! dense
  have np : 0 < (Fintype.card V:ℝ) := by
    by_contra! nonpos
    rw [le_antisymm nonpos (Nat.cast_nonneg _)] at size
    linarith only [size]
  have pos := (show 0 < ε*(Fintype.card V:ℝ)^3 by positivity).trans_le
    (surviving_many crit le_rfl he eq size budget dense)
  obtain ⟨v,a,b,_,_,_,bad⟩ := resistant_triangle pos
  exact bad.rank_pair (by positivity) ⟨h.mono (subset_univ _),h.mono (subset_univ _)⟩

end Erdos917.TraceFit
