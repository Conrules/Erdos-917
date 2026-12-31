import Erdos917.ProfileSlope

/-!
# Adding the two contributions at a fixed input
-/

namespace Erdos917.Profile
open Finset
open scoped Classical

variable {Y : Type*} [Fintype Y] {ω u : Y → ℝ} {seen : Y → Prop}
  {q β w : ℝ} {f : Frame} {m : Mix}
  {x : ℝ}

theorem mix_outside (h : Inside f q β w) (hx : 0 ≤ x) (hz : m.z ≤ 40) :
    (if (f.d:ℝ) < f.k*x then (m.e:ℝ)*max (((m.ray f).A:ℝ) - (m.ray f).B*x) 0 else 0) ≤
      m.e * ((unitCost:ℝ)*external q β x (benefit ((m.z:ℝ)/20) q w x)) := by
  unfold external
  by_cases test : (f.d:ℝ) < f.k*x
  · rw [if_pos test,if_pos (h.switch hx test)]
    exact mul_le_mul_of_nonneg_left (mix_benefit h hx hz) (Nat.cast_nonneg m.e)
  · rw [if_neg test]
    unfold benefit
    split
    · exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (le_max_right _ _))
    · simp

theorem mix_value (h : Inside f q β w) (hx : 0 ≤ x) (hz : m.z ≤ 40) :
    (m.ray f).value f.d f.k x ≤
      (unitCost:ℝ)*m.c*((1+x)*benefit ((m.z:ℝ)/20) q w x) +
      (unitCost:ℝ)*m.e*external q β x (benefit ((m.z:ℝ)/20) q w x) := by
  have eq := mul_le_mul_of_nonneg_left (mix_benefit h hx hz)
    (show 0 ≤ (m.c:ℝ)*(1+x) by positivity)
  have b := add_le_add eq (mix_outside h hx hz)
  refine b.trans (le_of_eq ?_)
  ring

theorem mix_tested (p : Fits q β w ω u seen) (h : Inside f q β w) (hz : m.z ≤ 40)
    (y : Y) :
    ω y * tested seen (fun i => (m.ray f).value f.d f.k (u i)) y ≤
      ((unitCost:ℝ)*m.c)*(ω y * tested seen
        (fun i => (1+u i)*benefit ((m.z:ℝ)/20) q w (u i)) y) +
      ((unitCost:ℝ)*m.e)*(ω y * tested seen
        (fun i => external q β (u i) (benefit ((m.z:ℝ)/20) q w (u i))) y) := by
  by_cases hy : seen y
  · simp only [tested, if_pos hy]
    refine (mul_le_mul_of_nonneg_left (mix_value h (p.inputs y) hz) (p.nonneg y)).trans
      (le_of_eq ?_)
    ring
  · simp [tested,hy]

end Erdos917.Profile
