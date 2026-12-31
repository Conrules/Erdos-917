import Erdos917.ColumnDelete
import Erdos917.OutsidePacking

/-!
# Disjoint induced matchings at the fourth-power threshold
-/

namespace Erdos917.ColumnElim
open Finset Module Submodule
open scoped Classical

open SimpleGraph Real Avoiding

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {k m : ℕ} {ε δ L : ℝ}

/-- If the remaining induced matching number passes the fourth-power
test, vertices removed from the graph require a linear allowance. -/
theorem finite_deletion (crit : EdgeCritical G 5) {B : Finset V}
    (low : MatchingBound (without G B) m)
    (he : 0 < ε) (eq : δ = (ε/18)^3/6)
    (size : 1 < δ*Fintype.card V)
    (kp : 0 < k) (big : 8 ≤ (k:ℝ)*δ) (hL : 1 ≤ L) (wide : 2 ≤ L*δ)
    (grow : 4*(Variation.rate L)^2 ≤ log (Fintype.card V))
    (small : Variation.rate L*(30*(m:ℝ))^4*(1+log (log (Fintype.card V))) ≤
      (Fintype.card V:ℝ)^2*log (Fintype.card V))
    (allow : 2*((k:ℝ)+2)*B.card + 60*m ≤ δ/2*Fintype.card V) :
    (G.edgeFinset.card:ℝ) < (1/4+ε)*(Fintype.card V:ℝ)^2 := by
  have nz : 0 < Fintype.card V := by
    by_contra! zero
    norm_num [Nat.eq_zero_of_le_zero zero] at size
  have one : (1:ℝ) ≤ Fintype.card V := by exact_mod_cast nz
  have pass := Variation.diagonal one (by positivity) hL grow small
  have budget : (B.card:ℝ) ≤ δ*Fintype.card V := by
    linarith only [allow,Nat.cast_nonneg (α := ℝ) m,Nat.cast_nonneg (α := ℝ) B.card,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (Nat.cast_nonneg B.card)]
  apply varying_upper crit (reduced_deletion crit low) he eq size budget kp big hL wide
    (K := max (√(Fintype.card V:ℝ)) (30*m))
  · push_cast
    exact le_max_right _ _
  · push_cast
    exact pass
  · push_cast
    linarith only [allow]

/-- For fixed density excess the sizes of the individual matchings are
independent of the largest induced matching in the whole graph. -/
theorem fourth_packing (crit : EdgeCritical G 5)
    (he : 0 < ε) (eq : δ = (ε/18)^3/6)
    (size : 1 < δ*Fintype.card V)
    (kp : 0 < k) (big : 8 ≤ (k:ℝ)*δ) (hL : 1 ≤ L) (wide : 2 ≤ L*δ)
    (grow : 4*(Variation.rate L)^2 ≤ log (Fintype.card V))
    (small : Variation.rate L*(30*(m:ℝ))^4*(1+log (log (Fintype.card V))) ≤
      (Fintype.card V:ℝ)^2*log (Fintype.card V))
    (cap : 60*(m:ℝ) ≤ δ/4*Fintype.card V)
    (dense : (1/4+ε)*(Fintype.card V:ℝ)^2 ≤ G.edgeFinset.card) :
    ∃ S, Packed G m S ∧ δ/(8*((k:ℝ)+2))*Fintype.card V < S.card := by
  obtain ⟨S,p,low⟩ := maximal_packing G m
  refine ⟨S,p,?_⟩
  by_contra! few
  have h := mul_le_mul_of_nonneg_left few (show 0 ≤ 2*((k:ℝ)+2) by positivity)
  have prod : 2*((k:ℝ)+2)*(δ/(8*((k:ℝ)+2))*Fintype.card V) = δ/4*Fintype.card V := by
    have np : (k:ℝ)+2 ≠ 0 := by positivity
    field_simp
    ring
  rw [prod] at h
  exact dense.not_gt (finite_deletion crit low he eq size kp big hL wide grow small
    (by linarith only [h,cap]))

end Erdos917.ColumnElim
