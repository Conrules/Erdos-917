import Erdos917.RouteBarrier

/-!
# A quarter bound combining the local rank and two-star tests
-/

namespace Erdos917.ColumnElim
open Finset Module Submodule
open scoped Classical

open SimpleGraph Profile Crossing Rooted EdgeRows

variable {V : Type*} {G F : SimpleGraph V} {X Y S T : Finset V}
  {x y : V} {k t m : ℕ} {δ ε : ℝ}
  [Fintype V]

theorem many_barriers [DecidableRel F.Adj] (crit : EdgeCritical G 5) (le : F ≤ G)
    {w : ℝ} (he : 0 < ε) (eq : δ = (ε/18)^3/6)
    (size : 1 < δ*Fintype.card V) (budget : (t:ℝ) ≤ δ*Fintype.card V)
    (kp : 0 < k) (big : 8 ≤ (k:ℝ)*δ)
    (sq : w ≤ δ^2*Fintype.card V)
    (add : 2*((k:ℝ)+2)*t + w ≤ δ/2*Fintype.card V)
    (dense : (1/4+ε)*(Fintype.card V:ℝ)^2 ≤ F.edgeFinset.card) :
    ε*(Fintype.card V:ℝ)^3 ≤ triangleSum F (blocked G F t δ w) := by
  have pos : 0 < δ := by rw [eq]; positivity
  have npos : 0 < (Fintype.card V : ℝ) := by
    by_contra! no
    rw [le_antisymm no (Nat.cast_nonneg _)] at size
    linarith only [size]
  refine (surviving_many crit le he eq size budget dense).trans ?_
  exact sum_le_sum fun v _ => sum_le_sum fun a _ => sum_le_sum fun b _ =>
    barrier_transfer le pos (Nat.cast_pos.mp npos) kp big sq add v a b


open Filter

omit [Fintype V] in
/-- A sequence exceeds the quarter bound only if a positive
proportion of its ordered triangles fail both tests at every corner. -/
theorem star_limit {A F : ∀ n : ℕ, SimpleGraph (Fin n)} {t : ℕ → ℕ}
    (crit : ∀ᶠ n in atTop, EdgeCritical (A n) 5)
    (sub : ∀ᶠ n in atTop, F n ≤ A n)
    (lost : ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop,
      ((A n).edgeSet.ncard:ℝ) ≤ (F n).edgeSet.ncard + η*(n:ℝ)^2)
    (budget : ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, (t n:ℝ) ≤ η*n)
    (few : ∀ d ρ η : ℝ, 0 < d → 0 < ρ → 0 < η → ∀ᶠ n in atTop,
      triangleSum (F n) (blocked (A n) (F n) (t n) d (ρ*n)) ≤ η*(n:ℝ)^3)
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
    few δ ρ (ε/4) pos rp (by positivity), eventually_ge_atTop N, eventually_gt_atTop 0]
    with n c le l b a f huge np
  have size : 1 < δ*n := by
    rw [mul_comm]
    exact (div_lt_iff₀ pos).mp (hn.trans_le (Nat.cast_le.mpr huge))
  obtain ⟨sq,add⟩ := rates (d := δ) (b := ρ*n) k (Nat.cast_nonneg n) a le_rfl
  have bound : ((F n).edgeFinset.card:ℝ) < (1/4+ε/2)*(n:ℝ)^2 := by
    by_contra! dense
    have low := many_barriers c le (t := t n) (ε := ε/2) (δ := δ) (w := ρ*n)
      (by positivity) rfl (by rwa [Fintype.card_fin]) (by rwa [Fintype.card_fin])
      kp big (by rwa [Fintype.card_fin]) (by rwa [Fintype.card_fin]) (by rwa [Fintype.card_fin])
    rw [Fintype.card_fin] at low
    have lt := mul_lt_mul_of_pos_right (show ε/4 < ε/2 by linarith only [he])
      (by positivity : (0:ℝ) < (n:ℝ)^3)
    exact not_lt.mpr (low.trans f) lt
  rw [edgeFinset_card, Set.fintypeCard_eq_ncard] at bound
  linarith only [l,bound]


end Erdos917.ColumnElim
