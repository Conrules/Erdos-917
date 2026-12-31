import Erdos917.SelectorRectangle

/-!
# The finite quarter bound with two induced matching parameters
-/

namespace Erdos917.Selector
open Finset SimpleGraph
open scoped Classical

noncomputable section

open Avoiding EdgeRows Rooted TraceFit

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {X Y B : Finset V}
  {P Q : V → V → Prop} {m k r s t : ℕ} {L K D δ ε : ℝ}

theorem upper [DecidableRel G.Adj] (crit : EdgeCritical G 5)
    (low : MatchingBound (without G B) m) (high : MatchingBound G k)
    (he : 0 < ε) (eq : δ = (ε/18)^3/6)
    (size : 1 < δ*Fintype.card V) (budget : 2*(B.card:ℝ) ≤ δ*Fintype.card V)
    (hL : 1 ≤ L) (wide : 4 ≤ L*δ) (width : 30*(k:ℝ) ≤ K)
    (pass : Pass (Fintype.card V) L (30*(m:ℝ)) K) :
    (G.edgeFinset.card:ℝ) < (1/4+ε)*(Fintype.card V:ℝ)^2 := by
  by_contra! dense
  have np : 0 < (Fintype.card V:ℝ) := by
    by_contra! nonpos
    rw [le_antisymm nonpos (Nat.cast_nonneg _)] at size
    linarith only [size]
  have count : (B.card:ℝ) ≤ δ*Fintype.card V := by
    linarith only [budget,Nat.cast_nonneg (α:=ℝ) B.card]
  have h := Crossing.surviving_many crit le_rfl he eq size count dense
  have pos := (show 0 < ε*(Fintype.card V:ℝ)^3 by positivity).trans_le h
  obtain ⟨v,a,b,_,_,_,bad⟩ := Crossing.resistant_triangle pos
  have e : ((30*k:ℕ):ℝ) ≤ K := by push_cast; exact width
  have f : Pass (Fintype.card V) L (↑(30*m:ℕ)) K := by push_cast; exact pass
  exact bad.1 (small (Nat.cast_pos.mp np) hL wide budget (Draw.match_budget crit low high _)
    (Draw.match_budget crit low high _) e e f f)

/-- A common choice of the two density parameters for all orders. -/
def depth (ε : ℝ) := (ε/18)^3/6

def reach (ε : ℝ) := 1+4/depth ε

theorem depth_pos (h : 0 < ε) : 0 < depth ε := by unfold depth; positivity

theorem reach_one (h : 0 < ε) : 1 ≤ reach ε := by
  have := depth_pos h
  unfold reach
  exact le_add_of_nonneg_right (by positivity)

theorem reach_wide (h : 0 < ε) : 4 ≤ reach ε*depth ε := by
  have := depth_pos h
  rw [reach,add_mul,div_mul_cancel₀ _ this.ne']
  linarith

end

end Erdos917.Selector
