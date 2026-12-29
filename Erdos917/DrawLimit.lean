import Erdos917.DrawMatch
import Erdos917.DrawLog

/-!
# The quarter bound with a double logarithm in the matching condition
-/

namespace Erdos917.Draw
open Finset SimpleGraph
open scoped Classical

open EdgeRows Rooted Avoiding Filter Real

variable {A : ∀ n : ℕ, SimpleGraph (Fin n)} {b : ∀ n : ℕ, Finset (Fin n)}
  {r s : ℕ → ℕ} {ε : ℝ}


theorem with_exceptions (crit : ∀ᶠ n in atTop, EdgeCritical (A n) 5)
    (low : ∀ᶠ n in atTop, MatchingBound (without (A n) (b n)) (r n))
    (high : ∀ᶠ n in atTop, MatchingBound (A n) (s n))
    (few : ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, ((b n).card:ℝ) ≤ η*n)
    (test : ∀ d : ℝ, 0 < d → ∀ᶠ n : ℕ in atTop, Pass n d (30*r n) (30*s n))
    (he : 0 < ε) :
    ∀ᶠ n in atTop, ((A n).edgeSet.ncard:ℝ) < (1/4+ε)*(n:ℝ)^2 := by
  let δ := (ε/18)^3/8
  have pos : 0 < δ := by unfold δ; positivity
  obtain ⟨N,hn⟩ := exists_nat_gt (1/δ)
  filter_upwards [crit,low,high,few δ pos,test δ pos,eventually_ge_atTop N]
    with n c l h f u big
  have size : 1 < δ*n := by
    rw [mul_comm]
    exact (div_lt_iff₀ pos).mp (hn.trans_le (Nat.cast_le.mpr big))
  have bound := upper c l h he (δ:=δ) rfl (by rwa [Fintype.card_fin])
    (by rwa [Fintype.card_fin]) (by rwa [Fintype.card_fin])
  rwa [edgeFinset_card,Set.fintypeCard_eq_ncard,Fintype.card_fin] at bound

theorem pass_diagonal {d : ℝ} (dp : 0 < d) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, (m:ℝ)^2 ≤ rate d/900*n*log (log n) →
      Pass n d (30*m) (30*m) := by
  filter_upwards [eventually_window dp] with n win m small
  by_cases z : m = 0
  · subst m
    left
    simp only [mul_zero,Nat.cast_zero,zero_mul]
    positivity
  right
  apply win _ (by have : 0 < m := Nat.pos_of_ne_zero z; positivity)
  push_cast
  linarith only [small]

/-- The maximum size of an induced matching may grow faster than a
constant times the square root of the number of vertices. -/
theorem double_log (crit : ∀ᶠ n in atTop, EdgeCritical (A n) 5)
    (high : ∀ᶠ n in atTop, MatchingBound (A n) (s n))
    (small : ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, (s n:ℝ)^2 ≤ η*n*log (log n))
    (he : 0 < ε) :
    ∀ᶠ n in atTop, ((A n).edgeSet.ncard:ℝ) < (1/4+ε)*(n:ℝ)^2 := by
  have low : ∀ᶠ n in atTop, MatchingBound (without (A n) ∅) (s n) := by
    filter_upwards [high] with n h
    have eq : without (A n) ∅ = A n := by ext; simp [without]
    rwa [eq]
  apply with_exceptions (b:=fun _ => ∅) crit low high _ _ he
  · intro η pos
    filter_upwards with n
    simp only [card_empty,Nat.cast_zero]
    positivity
  intro d dp
  filter_upwards [pass_diagonal dp,small (rate d/900) (div_pos (rate_pos dp) (by norm_num))]
    with n pass bound
  exact pass _ bound

end Erdos917.Draw
