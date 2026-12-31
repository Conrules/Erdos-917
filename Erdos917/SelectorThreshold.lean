import Erdos917.SelectorPower

/-!
# A finite bound using only the induced matching number of the original graph
-/

namespace Erdos917.Selector
open Finset SimpleGraph
open scoped Classical

noncomputable section

open Real Avoiding EdgeRows Rooted

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {X Y B : Finset V}
  {P Q : V → V → Prop} {m k r s t : ℕ} {L K D δ ε : ℝ}

def rate (L : ℝ) : ℝ := 2*price L+1

theorem rate_pos (hL : 1 ≤ L) : 0 < rate L := by
  have := price_pos hL
  unfold rate
  positivity

theorem diagonal {n u : ℝ} (hn : 1 ≤ n) (hu : 0 ≤ u) (hL : 1 ≤ L)
    (grow : rate L ≤ log n) (small : rate L*u^8 ≤ n^4*log n) :
    Pass n L u (max (√n) u) := by
  have np : 0 < n := by linarith
  have one : 1 ≤ √n := Real.one_le_sqrt.mpr hn
  have sc : n ≤ (max (√n) u)^2 := by
    simpa only [Real.sq_sqrt np.le] using
      (pow_le_pow_left₀ (Real.sqrt_nonneg n) (le_max_left (√n) u) 2)
  apply pass_of_eighth hL np hu (le_max_right _ _) (one.trans (le_max_left _ _)) sc
  rcases le_total (√n) u with e|e
  · rw [max_eq_right e]
    exact small
  rw [max_eq_left e,show (√n)^8 = n^4 by
    rw [show (8:ℕ) = 2*4 by decide,pow_mul,Real.sq_sqrt np.le],mul_comm]
  exact mul_le_mul_of_nonneg_left grow (by positivity)

/-- The same hypothesis covers the definition allowing isolated vertices. -/
theorem finite [DecidableRel G.Adj] (crit : EdgeCritical G 5)
    (bound : MatchingBound G m) (he : 0 < ε)
    (size : 1 < depth ε*Fintype.card V)
    (grow : rate (reach ε) ≤ log (Fintype.card V))
    (small : rate (reach ε)*(30*(m:ℝ))^8 ≤
      (Fintype.card V:ℝ)^4*log (Fintype.card V)) :
    (G.edgeFinset.card:ℝ) < (1/4+ε)*(Fintype.card V:ℝ)^2 := by
  have nz : 0 < Fintype.card V := by
    by_contra! zero
    norm_num [Nat.eq_zero_of_le_zero zero] at size
  have one : (1:ℝ) ≤ Fintype.card V := by exact_mod_cast nz
  have low : MatchingBound (without G ∅) m := by
    have eq : without G ∅ = G := by ext; simp [without]
    rwa [eq]
  have pass := diagonal one (by positivity) (reach_one he) grow small
  exact upper crit low bound he (δ:=depth ε) rfl size (by rw [card_empty,Nat.cast_zero,mul_zero]; linarith only [size])
    (reach_one he) (reach_wide he) (le_max_right _ _) pass

end

end Erdos917.Selector
