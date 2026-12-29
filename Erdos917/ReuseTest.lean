import Erdos917.ReuseBound

/-!
# A finite quarter-density test with a scale for exceptional edges
-/

namespace Erdos917.Reuse
open SimpleGraph Finset
open scoped Classical

open Draw Avoiding TraceFit EdgeRows Rooted

variable {V I : Type*} {G : SimpleGraph V} {X Y : Finset V}
  {P : V → V → Prop} {m k t : ℕ} {D : ℝ}


theorem estimate {n r a M u d : ℝ} (hn : 0 < n) (hu : 0 < u)
    (rank : 4*r ≤ d*n) (exceptional : 2*a ≤ d*n*u)
    (first : 4*M*u^t ≤ d*n) (second : 4*M^(t+1)*u^t ≤ d*n^t) :
    (2*r*n+a*(n/u))*(n/u)^t + 2*M*n^(t+1)+2*n^2*M^(t+1) ≤
      2*d*n^2*(n/u)^t := by
  have eq : n/u*u = n := div_mul_cancel₀ _ hu.ne'
  have p : 0 < n/u := div_pos hn hu
  have e := mul_le_mul_of_nonneg_right exceptional p.le
  rw [mul_assoc (d*n),mul_comm u,eq] at e
  have low : 2*r*n + a*(n/u) ≤ d*n^2 := by
    linarith only [mul_le_mul_of_nonneg_right rank hn.le,e]
  apply le_of_mul_le_mul_right _ (pow_pos hu t)
  simp only [add_mul,mul_assoc _ ((n/u)^t),← mul_pow,eq]
  rw [pow_succ n t]
  linarith only [mul_le_mul_of_nonneg_right low (pow_nonneg hn.le t),
    mul_le_mul_of_nonneg_right first (show 0 ≤ n^t*n by positivity),
    mul_le_mul_of_nonneg_right second (sq_nonneg n)]

/-- The sampling depth and the scale can depend on the particular graph. -/
theorem finite_test [Fintype V] [DecidableRel G.Adj] {ε δ u : ℝ} {s : ℕ}
    (crit : EdgeCritical G 5) (he : 0 < ε)
    (eq : δ = (ε/18)^3/6) (size : 1 < δ*Fintype.card V)
    (fit : Fits G univ P s) (mb : MatchingBound G m)
    (hu : 0 < u) (rank : 4*(s:ℝ) ≤ δ*Fintype.card V)
    (few : 2*cost univ (missed G P) ≤ δ*Fintype.card V*u)
    (first : 4*(30*(m:ℝ))*u^t ≤ δ*Fintype.card V)
    (second : 4*(30*(m:ℝ))^(t+1)*u^t ≤ δ*(Fintype.card V:ℝ)^t) :
    (G.edgeFinset.card:ℝ) < (1/4+ε)*(Fintype.card V:ℝ)^2 := by
  have np : 0 < (Fintype.card V:ℝ) := by
    by_contra! nonpos
    rw [le_antisymm nonpos (Nat.cast_nonneg _)] at size
    linarith only [size]
  by_contra! dense
  exact (necessary crit le_rfl he eq size dense fit mb (div_pos np hu) t).not_ge
    (estimate np hu rank few first second)

end Erdos917.Reuse
