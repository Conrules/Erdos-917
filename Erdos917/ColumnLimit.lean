import Erdos917.ColumnMany

/-!
# A quarter bound with only a product of the residual private-set bounds
-/

namespace Erdos917.ColumnElim
open Finset Module Submodule
open scoped Classical

open Filter SimpleGraph EdgeRows Rooted

variable {ε : ℝ}

/-- It suffices to pass the test in one cyclic position of almost every
retained triangle. The discarded vertices and both fitted families may
depend on that triangle. -/
theorem local_limit {A F : ∀ n : ℕ, SimpleGraph (Fin n)} {t : ℕ → ℕ}
    (crit : ∀ᶠ n in atTop, EdgeCritical (A n) 5)
    (sub : ∀ᶠ n in atTop, F n ≤ A n)
    (lost : ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop,
      ((A n).edgeSet.ncard:ℝ) ≤ (F n).edgeSet.ncard + η*(n:ℝ)^2)
    (budget : ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, (t n:ℝ) ≤ η*n)
    (few : ∀ ρ η : ℝ, 0 < ρ → 0 < η → ∀ᶠ n in atTop,
      triangleSum (F n) (survives (A n) (F n) (t n) (ρ*n)) ≤ η*(n:ℝ)^3)
    (he : 0 < ε) :
    ∀ᶠ n in atTop, ((A n).edgeSet.ncard:ℝ) < (1/4+ε)*(n:ℝ)^2 := by
  let δ := ((ε/2)/18)^3/6
  have pos : 0 < δ := by unfold δ; positivity
  obtain ⟨k,hk⟩ := exists_nat_gt (8/δ)
  have big := ((div_lt_iff₀ pos).mp hk).le
  have kp : 0 < k := Nat.cast_pos.mp (lt_trans (by positivity) hk)
  obtain ⟨N,hn⟩ := exists_nat_gt (1/δ)
  let ρ := min (δ^2) (δ/4)
  have rp : 0 < ρ := by unfold ρ; exact lt_min (by positivity) (by positivity)
  filter_upwards [crit, sub, lost (ε/2) (by positivity), budget δ pos,
    budget (δ/(8*((k:ℝ)+2))) (by positivity),
    few ρ (ε/4) rp (by positivity), eventually_ge_atTop N, eventually_gt_atTop 0]
    with n c le l b a f huge np
  have size : 1 < δ*n := by
    rw [mul_comm]
    exact (div_lt_iff₀ pos).mp (hn.trans_le (Nat.cast_le.mpr huge))
  obtain ⟨sq,add⟩ := rates (d := δ) (b := ρ*n) k (Nat.cast_nonneg n) a le_rfl
  have bound : ((F n).edgeFinset.card:ℝ) < (1/4+ε/2)*(n:ℝ)^2 := by
    by_contra! dense
    have low := many c le (t := t n) (ε := ε/2) (δ := δ) (w := ρ*n)
      (by positivity) rfl (by rwa [Fintype.card_fin]) (by rwa [Fintype.card_fin])
      kp big (by rwa [Fintype.card_fin]) (by rwa [Fintype.card_fin]) (by rwa [Fintype.card_fin])
    rw [Fintype.card_fin] at low
    have lt := mul_lt_mul_of_pos_right (show ε/4 < ε/2 by linarith only [he])
      (by positivity : (0:ℝ) < (n:ℝ)^3)
    exact not_lt.mpr (low.trans f) lt
  rw [edgeFinset_card, Set.fintypeCard_eq_ncard] at bound
  linarith only [l,bound]

/-- In particular, after removing a sublinear set of vertices and
fitting at sublinear rank per copy, it is enough that the remaining
private-set bound be little-oh of the square root of the order. -/
theorem mixed_limit {A : ∀ n : ℕ, SimpleGraph (Fin n)} {t m : ℕ → ℕ}
    (crit : ∀ᶠ n in atTop, EdgeCritical (A n) 5)
    (budget : ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, (t n:ℝ) ≤ η*n)
    (small : ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, ((m n:ℝ)+1)^2 ≤ η*n)
    (res : ∀ᶠ n in atTop, Reduced (A n) univ (t n) (m n))
    (he : 0 < ε) :
    ∀ᶠ n in atTop, ((A n).edgeSet.ncard:ℝ) < (1/4+ε)*(n:ℝ)^2 := by
  refine local_limit (F := A) crit (Eventually.of_forall fun _ => le_rfl)
    (fun η _ => Eventually.of_forall fun _ => le_add_of_nonneg_right (by positivity))
    budget ?_ he
  intro ρ η rp ep
  filter_upwards [small ρ rp, res] with n bound ok
  have zero (v a b : Fin n) : survives (A n) (A n) (t n) (ρ*n) v a b = 0 := by
    unfold survives
    apply if_pos
    left
    exact ⟨m n,m n,ok.mono (subset_univ _),ok.mono (subset_univ _),by rwa [← sq]⟩
  simp only [triangleSum, zero, sum_const_zero]
  positivity

end Erdos917.ColumnElim
