import Erdos917.DrawAbundance
import Erdos917.FitTotal

/-!
# A bound on induced matchings before and after a vertex deletion
-/

namespace Erdos917.Draw
open Finset SimpleGraph
open scoped Classical

open EdgeRows Rooted Avoiding TraceFit

variable {V : Type*} {G : SimpleGraph V} {B : Finset V} {m k t : ℕ} {δ ε : ℝ}


theorem match_budget (crit : EdgeCritical G 5)
    (low : MatchingBound (without G B) m) (high : MatchingBound G k) (X : Finset V) :
    Budget G X B.card (30*m) (30*k) := by
  apply TraceFit.from_window
  have trim : Trimmed X (X \ B) B.card := by
    refine ⟨sdiff_subset,card_le_card ?_⟩
    intro x hx
    obtain ⟨a,b⟩ := mem_sdiff.mp hx
    by_contra h
    exact b (mem_sdiff.mpr ⟨a,h⟩)
  exact ⟨_,B,trim,le_rfl,matching_profile crit low high (fun _ hx => (mem_sdiff.mp hx).2)⟩

variable [Fintype V]

theorem earlier {F : SimpleGraph V} {v a b : V} (h : Resistant G F t δ v a b) :
    TraceFit.Resistant G F t (δ^2*Fintype.card V) v a b :=
  ⟨fun e => h.1 (light_of_cheap e),fun e => h.2.1 (light_of_cheap e),
    fun e => h.2.2 (light_of_cheap e)⟩

theorem upper [DecidableRel G.Adj] (crit : EdgeCritical G 5)
    (low : MatchingBound (without G B) m) (high : MatchingBound G k)
    (he : 0 < ε) (eq : δ = (ε/18)^3/8)
    (size : 1 < δ*Fintype.card V) (budget : (B.card:ℝ) ≤ δ*Fintype.card V)
    (pass : Pass (Fintype.card V) δ (30*m) (30*k)) :
    (G.edgeFinset.card:ℝ) < (1/4+ε)*(Fintype.card V:ℝ)^2 := by
  by_contra! dense
  have np : 0 < (Fintype.card V:ℝ) := by
    by_contra! nonpos
    rw [le_antisymm nonpos (Nat.cast_nonneg _)] at size
    linarith only [size]
  have pos := (show 0 < ε*(Fintype.card V:ℝ)^3 by positivity).trans_le
    (surviving_many crit le_rfl he eq size budget dense)
  obtain ⟨v,a,b,_,_,_,bad⟩ := resistant_triangle pos
  exact bad.1 ⟨_,_,_,_,match_budget crit low high _,match_budget crit low high _,pass,pass⟩

end Erdos917.Draw
