import Erdos917.CubeDirection

/-!
# Bounding opposite signed sums by short subsums
-/

namespace Erdos917.TraceFit.Cube
open Finset
open scoped Classical

variable {D : Type*} [Fintype D] {k : ℕ} {f : ℕ → ℚ}

open SimpleGraph

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {r t B δ ε : ℝ} {u v x y : E}

variable {a b : D → ℚ} {g : D → E} {L : ℕ}

noncomputable def signed (g : D → E) (a : D → ℚ) :=
  ∑ i, (a i : ℝ) • g i

def Short (g : D → E) (L : ℕ) (B : ℝ) : Prop :=
  ∀ s : Finset D, s.card ≤ L → ∀ a, Signs a → ‖∑ i ∈ s, (a i : ℝ) • g i‖ ≤ B

theorem signed_add (g : D → E) (ha : Signs a) (hb : Signs b) :
    signed g a + signed g b =
      (2:ℝ) • ∑ i ∈ diff (fun i => -a i) b, (a i : ℝ) • g i := by
  rw [signed,signed,← sum_add_distrib,diff,sum_filter,smul_sum]
  apply sum_congr rfl
  intro i _
  rcases ha i with h|h <;> rcases hb i with e|e <;>
    norm_num [h,e,two_smul]

theorem Short.opposite (h : Short g L B) (ha : Signs a) (hb : Signs b)
    (near : dist (fun i => -a i) b ≤ L) :
    ‖signed g a + signed g b‖ ≤ 2*B := by
  rw [signed_add g ha hb,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact mul_le_mul_of_nonneg_left (h _ near a ha) (by norm_num)

theorem Short.transfer (h : Short g L B) (ha : Signs a) (hb : Signs b)
    (near : dist (fun i => -a i) b ≤ L)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hr : 0 < r) (ht : 0 ≤ t)
    (fwd : signed g a = r • u) (rev : signed g b = t • v)
    (hx : ‖x-u‖ ≤ ε) (hy : ‖y-v‖ ≤ ε) (budget : 4*B ≤ r*(δ-2*ε)) :
    ‖x+y‖ ≤ δ := by
  have net := h.opposite ha hb near
  rw [fwd,rev] at net
  have d := small_direction_sum hu hv hr.le ht net
  apply transfer_error hx hy (B:=δ-2*ε) _ (by linarith)
  apply le_of_mul_le_mul_left _ hr
  linarith only [d,budget]

end Erdos917.TraceFit.Cube
