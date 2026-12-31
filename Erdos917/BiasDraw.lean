import Erdos917.BiasMiss
import Erdos917.BiasTest

/-!
# Rare marks supply a random trial and a set of vertices to remove
-/

namespace Erdos917.Bias
open Finset SimpleGraph
open scoped Classical

noncomputable section

open Charge

open Draw

variable {V I : Type*} [Fintype V] {F : Network V I} {d : Rates} {i : I}
    {X Y U : Finset V} {x y z : V} {w g : V → ℝ} {a q τ : ℝ}
    {p : V → ℝ} {r : V → Prop} {f : V → Bool}

def select (F : Network V I) (d : Rates) (w : V → ℝ) (f : V → Bool) (x : V) : ℝ :=
  w x * capped d w (F.seeds x) f

def clearAt (F : Network V I) (f : V → Bool) (y : V) : Prop :=
  Miss (F.inside y) f

theorem Bounds.trial (h : Bounds F d w) (f : V → Bool) : Trial w (select F d w f) := by
  refine ⟨fun x => mul_nonneg (h.non x) (h.capped_nn _ _),?_,?_⟩
  · intro x
    unfold select
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right (capped_le _ _ _ _) (h.non x)).trans (h.cap x)
  intro x nz
  exact (h.non x).lt_of_ne (fun z => nz (by simp [select,← z]))

theorem Bounds.lower (h : Bounds F d w) (X : Finset V) :
    (∑ x ∈ X, w x)/2 ≤ avg (prior d w) (fun f => ∑ x ∈ X, select F d w f x) := by
  rw [avg_sum,sum_div]
  apply sum_le_sum
  intro x _
  simp only [select,avg_smul]
  rcases (h.non x).eq_or_lt with e|e
  · rw [← e,zero_mul,zero_div]
  rw [div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left (h.mean_ge (h.seeds e)) e.le

theorem Bounds.toss (h : Bounds F d w) (Y : Finset V) :
    avg (prior d w) (fun f => tossed Y w (clearAt F f)) ≤
      Real.exp (-(4*d.b))*(∑ y ∈ Y, w y) := by
  unfold tossed
  rw [avg_sum,mul_sum]
  apply sum_le_sum
  intro y _
  have eq (f) : (if clearAt F f y then 0 else w y) =
      (if Miss (F.inside y) f then 0 else 1)*w y := by
    unfold clearAt
    split <;> simp
  simp_rw [eq]
  rw [avg_mul]
  rcases (h.non y).eq_or_lt with e|e
  · rw [← e,mul_zero,mul_zero]
  exact mul_le_mul_of_nonneg_right (h.discard (h.own y e)) e.le

theorem Bounds.paid (h : Bounds F d w) (Y : Finset V)
    {M : ℝ} (non : 0 ≤ M) (size : ∑ y ∈ Y, w y ≤ d.t*M) :
    Real.exp (2*d.b) * avg (prior d w) (fun f => tossed Y w (clearAt F f)) ≤ M := by
  apply le_trans (mul_le_mul_of_nonneg_left ((h.toss Y).trans
    (mul_le_mul_of_nonneg_left size (Real.exp_pos _).le)) (Real.exp_pos _).le)
  rw [← mul_assoc,← Real.exp_add,show (2*(d.b:ℝ))+ -(4*d.b) = -(2*d.b) by ring]
  linarith only [mul_le_mul_of_nonneg_right d.tail non]

end

end Erdos917.Bias
