import Erdos917.ProfileIntegers
import Erdos917.ProfileBounds

/-!
# An integer slope underestimates the benefit throughout its frame
-/

namespace Erdos917.Profile
open Finset
open scoped Classical

variable {Y : Type*} [Fintype Y] {ω u : Y → ℝ} {seen : Y → Prop}
  {q β w : ℝ} {f : Frame} {m : Mix}
  {x : ℝ}

theorem Inside.half_mass (h : Inside f q β w) : toMass f.Q ≤ 1/2 := by
  have a : f.Q ≤ 32768 := h.half
  unfold toMass base
  have r : (f.Q:ℝ) ≤ 32768 := by exact_mod_cast a
  norm_num
  linarith

theorem mix_small (h : m.z ≤ 40) : (m.z:ℝ)/20 ≤ 2 := by
  have hz : (m.z:ℝ) ≤ 40 := by exact_mod_cast h
  linarith only [hz]

theorem raw_slope (m : Mix) (f : Frame) (x : ℝ)
    (qhalf : f.Q ≤ base/2) (hz : m.z ≤ 40) :
    ((m.ray f).A:ℝ) - (m.ray f).B*x =
      unitCost * (((m.z:ℝ)/20)*(2-((m.z:ℝ)/20)*toMass f.Q) -
        (toMass f.W + toMass f.Q*((m.z:ℝ)/20)*(2-((m.z:ℝ)/20)*toMass f.Q))*x) := by
  have small := Nat.mul_le_mul hz (qhalf.trans (Nat.div_le_self _ _))
  change m.z * f.Q ≤ 2621440 at small
  simp only [Mix.ray,Nat.cast_mul,Nat.cast_add,Nat.cast_sub small,toMass,unitCost,base,
    Nat.cast_pow,Nat.cast_ofNat]
  ring

theorem mix_benefit (h : Inside f q β w) (hx : 0 ≤ x) (hz : m.z ≤ 40) :
    max (((m.ray f).A:ℝ) - (m.ray f).B*x) 0 ≤
      unitCost * benefit ((m.z:ℝ)/20) q w x := by
  have le := benefit_le hx h.qmax h.half_mass h.wmax (by positivity) (mix_small hz)
  apply le_trans _ (mul_le_mul_of_nonneg_left le (Nat.cast_nonneg unitCost))
  rw [raw_slope _ _ _ h.half hz,benefit,mul_max_of_nonneg _ _ (Nat.cast_nonneg unitCost),
    mul_zero]

theorem mix_cost (m : Mix) (f : Frame) :
    (m.cost f:ℝ) = unitCost*(((m.z:ℝ)/20)^2*
      (m.c*(toMass f.V*(toMass f.V+toMass f.W)+1/16777216) +
       m.e*(toMass f.Q*toMass f.W+1/16777216))) := by
  unfold Mix.cost unitCost toMass base
  push_cast
  ring

end Erdos917.Profile
