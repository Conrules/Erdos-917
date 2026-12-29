import Erdos917.ReuseTest

/-!
# The quarter bound from a low-rank representation with sparse exceptions
-/

namespace Erdos917.Reuse
open SimpleGraph Finset
open scoped Classical

open Draw Avoiding TraceFit EdgeRows Rooted

variable {V I : Type*} {G : SimpleGraph V} {X Y : Finset V}
  {P : V → V → Prop} {m k t : ℕ} {D : ℝ}


open Filter

theorem rescale {C d x y : ℝ} (cp : 0 < C) (h : x ≤ d/C*y) : C*x ≤ d*y := by
  apply (mul_le_mul_of_nonneg_left h cp.le).trans
  rw [← mul_assoc,mul_div_cancel₀ _ cp.ne']

/-- The average number of exceptions per vertex can grow with n.
The exponent t is fixed, and no uniform degree bound on the exceptions is needed. -/
theorem sparse_limit {A : ∀ n : ℕ, SimpleGraph (Fin n)}
    {p : ∀ n : ℕ, Fin n → Fin n → Prop} {r s : ℕ → ℕ} {b : ℕ → ℝ} {ε : ℝ}
    (t : ℕ)
    (crit : ∀ᶠ n in atTop, EdgeCritical (A n) 5)
    (fit : ∀ᶠ n in atTop, Fits (A n) univ (p n) (r n))
    (mb : ∀ᶠ n in atTop, MatchingBound (A n) (s n))
    (small : ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, (r n:ℝ) ≤ η*n)
    (few : ∀ᶠ n in atTop, 0 < b n ∧ cost univ (missed (A n) (p n)) ≤ b n*n)
    (first : ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, b n^t*(s n:ℝ) ≤ η*n)
    (second : ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, b n^t*(s n:ℝ)^(t+1) ≤ η*(n:ℝ)^t)
    (he : 0 < ε) :
    ∀ᶠ n in atTop, ((A n).edgeSet.ncard:ℝ) < (1/4+ε)*(n:ℝ)^2 := by
  let d := (ε/18)^3/6
  have dp : 0 < d := by unfold d; positivity
  let c := 2/d
  have cp : 0 < c := by unfold c; positivity
  have dc : d*c = 2 := mul_div_cancel₀ _ dp.ne'
  obtain ⟨N,hn⟩ := exists_nat_gt (1/d)
  filter_upwards [crit,fit,mb,small (d/4) (by positivity),few,
    first (d/(4*30*c^t)) (by positivity),
    second (d/(4*30^(t+1)*c^t)) (by positivity),eventually_ge_atTop N]
    with n cr ft h rank e one two big
  have size : 1 < d*n := by
    rw [mul_comm]
    exact (div_lt_iff₀ dp).mp (hn.trans_le (Nat.cast_le.mpr big))
  have a : 4*(30*(s n:ℝ))*(c*b n)^t ≤ d*n := by
    rw [mul_pow]
    linarith only [rescale (by positivity) one]
  have z : 4*(30*(s n:ℝ))^(t+1)*(c*b n)^t ≤ d*(n:ℝ)^t := by
    rw [mul_pow,mul_pow]
    linarith only [rescale (by positivity) two]
  have f : 2*cost univ (missed (A n) (p n)) ≤ d*n*(c*b n) := by
    linarith only [e.2,congrArg (fun x => x*n*b n) dc]
  have limit := finite_test cr he (δ:=d) rfl (by rwa [Fintype.card_fin])
    ft h (mul_pos cp e.1) (by rw [Fintype.card_fin]; linarith only [rank])
    (by rwa [Fintype.card_fin]) (t:=t) (by rwa [Fintype.card_fin]) (by rwa [Fintype.card_fin])
  rwa [edgeFinset_card,Set.fintypeCard_eq_ncard,Fintype.card_fin] at limit

end Erdos917.Reuse
