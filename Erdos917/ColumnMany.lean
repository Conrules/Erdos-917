import Erdos917.ColumnBudget

/-!
# Many triangles survive the one-sided rank test
-/

namespace Erdos917.ColumnElim
open Finset Module Submodule
open scoped Classical

open TraceFit Rooted Avoiding EdgeRows

variable {V : Type*} {G F : SimpleGraph V} {X Y : Finset V}
  {P Q : V → V → Prop} {b r m k t : ℕ} {x y p q : V}
  {U : Fin r → V × Fin b → ℚ}
  [Fintype V] {δ ε : ℝ}

open Crossing

/-- Failure of the joint test in all three cyclic positions. -/
noncomputable def survives (G F : SimpleGraph V) (t : ℕ) (w : ℝ) (v a b : V) : ℝ :=
  if Joint G (link F v b) (link F v a) t w ∨
     Joint G (link F a v) (link F a b) t w ∨
     Joint G (link F b a) (link F b v) t w then 0 else 1

theorem transfer (le : F ≤ G) {w : ℝ} (pos : 0 < δ)
    (size : 0 < Fintype.card V)
    (kp : 0 < k) (big : 8 ≤ (k:ℝ)*δ)
    (sq : w ≤ δ^2*Fintype.card V)
    (add : 2*((k:ℝ)+2)*t + w ≤ δ/2*Fintype.card V) (v a b : V) :
    survivors G F t δ v a b ≤ survives G F t w v a b := by
  unfold survivors survives
  split
  · rename_i h
    rw [if_neg]
    rintro (j | j | j)
    · exact h.1 (small_rectangle le size j pos kp big sq add)
    · exact h.2.1 (small_rectangle le size j pos kp big sq add)
    · exact h.2.2 (small_rectangle le size j pos kp big sq add)
  · split <;> norm_num

theorem many [DecidableRel F.Adj] (crit : EdgeCritical G 5) (le : F ≤ G)
    {w : ℝ} (he : 0 < ε) (eq : δ = (ε/18)^3/6)
    (size : 1 < δ*Fintype.card V) (budget : (t:ℝ) ≤ δ*Fintype.card V)
    (kp : 0 < k) (big : 8 ≤ (k:ℝ)*δ)
    (sq : w ≤ δ^2*Fintype.card V)
    (add : 2*((k:ℝ)+2)*t + w ≤ δ/2*Fintype.card V)
    (dense : (1/4+ε)*(Fintype.card V:ℝ)^2 ≤ F.edgeFinset.card) :
    ε*(Fintype.card V:ℝ)^3 ≤ triangleSum F (survives G F t w) := by
  have pos : 0 < δ := by rw [eq]; positivity
  have npos : 0 < (Fintype.card V : ℝ) := by
    by_contra! no
    rw [le_antisymm no (Nat.cast_nonneg _)] at size
    linarith only [size]
  refine (surviving_many crit le he eq size budget dense).trans ?_
  exact sum_le_sum fun v _ => sum_le_sum fun a _ => sum_le_sum fun b _ =>
    transfer le pos (Nat.cast_pos.mp npos) kp big sq add v a b

/-- Convenient sufficient bounds for the parameters in the triangle test. -/
theorem rates {d a b n : ℝ} (k : ℕ) (np : 0 ≤ n)
    (ta : a ≤ d/(8*((k:ℝ)+2))*n) (wb : b ≤ min (d^2) (d/4)*n) :
    b ≤ d^2*n ∧ 2*((k:ℝ)+2)*a + b ≤ d/2*n := by
  have h₁ := wb.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) np)
  have h₂ := wb.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) np)
  have le := mul_le_mul_of_nonneg_left ta (show 0 ≤ 2*((k:ℝ)+2) by positivity)
  have e : 2*((k:ℝ)+2)*(d/(8*((k:ℝ)+2))*n) = d/4*n := by
    have pos : (k:ℝ)+2 ≠ 0 := by positivity
    field_simp
    ring
  rw [e] at le
  exact ⟨h₁,by linarith only [h₂,le]⟩

end Erdos917.ColumnElim
