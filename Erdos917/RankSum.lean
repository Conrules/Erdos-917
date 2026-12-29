import Erdos917.RankIntercept

/-!
# Summing the intercept estimate and its matching charges
-/

namespace Erdos917
open Finset SimpleGraph
open scoped Classical

variable {V : Type*} [Fintype V] {F G : SimpleGraph V} {W B D : Finset V}
    {a b : V} {m i q : ℕ} {d : ℝ}

set_option maxHeartbeats 1200000 in
theorem rank_sum (crit : EdgeCritical G 5) (pair : Coupled G F) (le : F ≤ G)
    (ab : F.Adj a b) (seen : ∀ z ∈ D, F.Adj a z ∧ F.Adj b z)
    (left : ∀ x ∈ W, x ≠ a ∧ ¬F.Adj a x ∧ F.Adj b x)
    (right : ∀ x ∈ B, x ≠ b ∧ ¬F.Adj b x ∧ F.Adj a x)
    (floor : ∀ x ∈ W, cost F 4 a ≤ cost F 4 x)
    (lower : ∀ z ∈ D, d ≤ cost F 4 z)
    (s : ShoreData G F b B m i q) :
    let A := max 0 (2*(W.card : ℝ)-cost F 4 a)
    let C := max 0 (2*(B.card : ℝ)-cost F 4 b-m)
    let T := 2*(Fintype.card V+2)-2*cost F 4 a-2*cost F 4 b-d
    ∃ R : ℝ, 0 ≤ R ∧ 2*R+holes F D W ≤ (D.card:ℝ)*W.card ∧
      2*T*R ≤ 2*D.card*extraCost F W (cost F 4 a)+W.card*extraCost F D d ∧
      D.card*(A*C) ≤ (D.card:ℝ)*holes F W B+
        C*(2*holes F D W+R)+2*A*holes F D B := by
  intro A C T
  choose! r non cap price pairBound using fun z hz =>
    trimmed_shift crit pair le ab (seen z hz).1 (seen z hz).2 left right floor s
  refine ⟨∑ z ∈ D, r z,sum_nonneg non,?_,?_,?_⟩
  · have t := sum_le_sum cap
    rw [sum_add_distrib,← mul_sum,← Nat.cast_sum,sum_const,nsmul_eq_mul] at t
    exact t
  · have pay (z) (hz : z ∈ D) :
        2*T*r z ≤ 2*extraCost F W (cost F 4 a)+W.card*(cost F 4 z-d) := by
      have up : 2*r z ≤ W.card := (le_add_of_nonneg_right
        (Nat.cast_nonneg (lackIn F W z))).trans (cap z hz)
      unfold T
      linarith only [price z hz,mul_le_mul_of_nonneg_right up (sub_nonneg.mpr (lower z hz))]
    have sum := sum_le_sum pay
    rw [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum] at sum
    unfold extraCost at sum ⊢
    linarith only [sum]
  have each (z) (hz : z ∈ D) :
      A*C ≤ holes F W B+C*(2* (lackIn F W z:ℝ)+r z)+(2*A)*(lackIn F B z:ℝ) := by
    obtain ⟨x,y,hx,hy,bx,by',bill⟩ := pairBound z hz
    rw [show 2*A*(lackIn F B z : ℝ) = A*(2*(lackIn F B z:ℝ)) by ring]
    exact rank_intercepts hx hy (add_nonneg (by positivity) (non z hz)) (by positivity)
      (by rw [← sub_sub]; exact bx) by' bill
  have sum := sum_le_sum each
  rw [sum_const,nsmul_eq_mul,sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,
    ← mul_sum,← mul_sum,sum_add_distrib,← mul_sum,← Nat.cast_sum,← Nat.cast_sum] at sum
  exact sum

end Erdos917
