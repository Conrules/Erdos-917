import Erdos917.ChargeRates
import Erdos917.ChargeAvoid

/-!
# Rates for rare marks and a stronger change of measure
-/

namespace Erdos917.Bias
open Finset SimpleGraph
open scoped Classical

noncomputable section

open Charge

open Real

variable {V : Type*} [Fintype V] {w : V → ℝ} {d : Rates} {x : V} {S T : Finset V}

def base (d : Rates) := exp (-(4*d.b))

def ceiling (d : Rates) := exp (10*d.b*d.t^2)

/-- Only the sample size and the utility parameter are used. -/
def budget (d : Rates) := exp (11*d.b*d.t^2)

theorem base_pos (d : Rates) : 0 < base d := exp_pos _

theorem base_le (d : Rates) : base d ≤ 1 := by
  rw [base,← exp_zero,exp_le_exp]
  linarith only [d.length]

theorem ceiling_pos (d : Rates) : 0 < ceiling d := exp_pos _

theorem ceiling_large (d : Rates) : 2 ≤ ceiling d := by
  have b : 100 ≤ (d.b:ℝ) := by linarith only [d.wide,d.size]
  have h := le_mul_of_one_le_right d.length.le (one_le_pow₀ d.size (n:=2))
  unfold ceiling
  linarith only [b,h,add_one_le_exp (10*d.b*d.t^2)]

theorem budget_pos (d : Rates) : 0 < budget d := exp_pos _

theorem room (d : Rates) : d.t*ceiling d ≤ budget d := by
  have h : d.t ≤ exp (d.b*d.t^2) := by
    have step := le_mul_of_one_le_right d.length.le (one_le_pow₀ d.size (n:=2))
    linarith only [step,d.wide,d.size,add_one_le_exp (d.b*d.t^2)]
  refine (mul_le_mul_of_nonneg_right h (ceiling_pos d).le).trans_eq ?_
  unfold budget ceiling
  rw [← exp_add]
  congr 1
  ring

theorem covers (d : Rates) : ceiling d ≤ budget d :=
  (le_mul_of_one_le_left (ceiling_pos d).le d.size).trans (room d)

theorem twice (d : Rates) : 2 ≤ budget d := (ceiling_large d).trans (covers d)

theorem time_le (d : Rates) : d.t ≤ budget d :=
  (le_mul_of_one_le_right d.pos.le (by linarith only [ceiling_large d])).trans (room d)

theorem bonus (d : Rates) : d.t*exp (4*d.b) ≤ exp (5*d.b) := by
  have u : d.t ≤ exp d.b := by linarith only [d.size,d.wide,add_one_le_exp d.b]
  refine (mul_le_mul_of_nonneg_right u (exp_pos _).le).trans_eq ?_
  rw [← exp_add]
  congr 1
  ring

structure Light (d : Rates) (w : V → ℝ) : Prop where
  non : ∀ v, 0 ≤ w v
  cap : ∀ v, budget d*w v ≤ 1

def prior (d : Rates) (w : V → ℝ) (x : V) : ℝ := base d*w x

def shifted (d : Rates) (w : V → ℝ) (S : Finset V) (x : V) : ℝ :=
  if x ∈ S then d.t*w x else prior d w x

omit [Fintype V]

theorem Light.half (h : Light d w) (x : V) : w x ≤ 1/2 := by
  linarith only [h.cap x,mul_le_mul_of_nonneg_right (twice d) (h.non x)]

theorem Light.prior_half (h : Light d w) (x : V) : prior d w x ≤ 1/2 :=
  (mul_le_of_le_one_left (h.non x) (base_le d)).trans (h.half x)

theorem Light.legal (h : Light d w) : Legal (prior d w) :=
  fun x => ⟨mul_nonneg (base_pos d).le (h.non x),by linarith only [h.prior_half x]⟩

theorem Light.raise (h : Light d w) (x : V) : prior d w x ≤ d.t*w x :=
  mul_le_mul_of_nonneg_right ((base_le d).trans d.size) (h.non x)

theorem Light.bound (h : Light d w) (x : V) : d.t*w x ≤ 1 :=
  (mul_le_mul_of_nonneg_right (time_le d) (h.non x)).trans (h.cap x)

theorem Light.valid (h : Light d w) (S : Finset V) : Legal (shifted d w S) := by
  intro x
  unfold shifted
  split
  · exact ⟨mul_nonneg d.pos.le (h.non x),h.bound x⟩
  exact h.legal x

end

end Erdos917.Bias
