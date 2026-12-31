import Erdos917.ChargeTest
import Erdos917.ChargeTail

/-!
# Randomizing the weights in the deterministic test
-/

namespace Erdos917.Charge
open Finset SimpleGraph
open scoped Classical

noncomputable section

variable {V I : Type*} [Fintype V] {F : Network V I} {d : Rates} {i : I}
    {X Y U : Finset V} {x y z : V} {w g : V → ℝ} {a q τ : ℝ}
    {p : V → ℝ} {r : V → Prop} {f : V → Bool}

open Draw

def Network.pick (F : Network V I) (d : Rates) (w : V → ℝ) (f : V → Bool) (x : V) : ℝ :=
  w x * batch d w (F.seeds x) f

def Network.pass (F : Network V I) (d : Rates) (w : V → ℝ) (f : V → Bool) (y : V) : Prop :=
  ordinary d w (F.inside y) f

theorem Control.trial (h : Control F d w) (f : V → Bool) : Trial w (F.pick d w f) := by
  refine ⟨fun x => mul_nonneg (h.non x) (h.positive _ _),?_,?_⟩
  · intro x
    unfold Network.pick
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right (batch_le _ _ _ _) (h.non x)).trans (h.cap x)
  intro x nz
  exact (h.non x).lt_of_ne (fun z => nz (by simp [Network.pick,← z]))

theorem Control.lower (h : Control F d w) (X : Finset V) :
    (∑ x ∈ X, w x)/2 ≤ avg (probe d w) (fun f => ∑ x ∈ X, F.pick d w f x) := by
  rw [avg_sum,sum_div]
  apply sum_le_sum
  intro x _
  simp only [Network.pick,avg_smul]
  rcases (h.non x).eq_or_lt with e|e
  · rw [← e,zero_mul,zero_div]
  rw [div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left (h.mean_ge (h.seeds e)) e.le

theorem Control.toss (h : Control F d w) (Y : Finset V) :
    avg (probe d w) (fun f => tossed Y w (F.pass d w f)) ≤
      Real.exp (-(4*d.b))*(∑ y ∈ Y, w y) := by
  unfold tossed
  rw [avg_sum,mul_sum]
  apply sum_le_sum
  intro y _
  have eq (f) : (if F.pass d w f y then 0 else w y) =
      (if ordinary d w (F.inside y) f then 0 else 1)*w y := by
    unfold Network.pass
    split <;> simp
  simp_rw [eq]
  rw [avg_mul]
  exact mul_le_mul_of_nonneg_right (h.discard _) (h.non y)

theorem Control.paid (h : Control F d w) (Y : Finset V)
    {M : ℝ} (non : 0 ≤ M) (size : ∑ y ∈ Y, w y ≤ d.t*M) :
    Real.exp (2*d.b) * avg (probe d w) (fun f => tossed Y w (F.pass d w f)) ≤ M := by
  apply le_trans (mul_le_mul_of_nonneg_left ((h.toss Y).trans
    (mul_le_mul_of_nonneg_left size (Real.exp_pos _).le)) (Real.exp_pos _).le)
  rw [← mul_assoc,← Real.exp_add,show (2*(d.b:ℝ))+ -(4*d.b) = -(2*d.b) by ring]
  linarith only [mul_le_mul_of_nonneg_right d.tail non]

end

end Erdos917.Charge
