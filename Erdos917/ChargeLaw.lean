import Erdos917.DrawLaw
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Products of Bernoulli laws with different probabilities
-/

namespace Erdos917.Charge
open Finset SimpleGraph
open scoped Classical

noncomputable section

variable {V : Type*} [Fintype V] {p : V → ℝ} {x : V} {S T : Finset V}

def law (p : V → ℝ) (f : V → Bool) : ℝ := ∏ v, Draw.coin (p v) (f v)

def avg (p : V → ℝ) (g : (V → Bool) → ℝ) : ℝ := ∑ f, law p f * g f

def Legal (p : V → ℝ) : Prop := ∀ v, 0 ≤ p v ∧ p v ≤ 1

theorem Legal.nonneg (h : Legal p) (f : V → Bool) : 0 ≤ law p f := by
  apply prod_nonneg
  intro v _
  unfold Draw.coin
  split
  · exact (h v).1
  exact sub_nonneg.mpr (h v).2

theorem normalized (p : V → ℝ) : ∑ f, law p f = 1 := by
  unfold law
  rw [← Fintype.prod_sum (fun v (b : Bool) => Draw.coin (p v) b)]
  simp [Draw.coin]

theorem avg_const (p : V → ℝ) (c : ℝ) : avg p (fun _ => c) = c := by
  unfold avg
  rw [← sum_mul,normalized,one_mul]

theorem avg_add (p : V → ℝ) (g h : (V → Bool) → ℝ) :
    avg p (fun f => g f + h f) = avg p g + avg p h := by
  simp only [avg,mul_add,sum_add_distrib]

theorem avg_sub (p : V → ℝ) (g h : (V → Bool) → ℝ) :
    avg p (fun f => g f - h f) = avg p g - avg p h := by
  simp only [avg,mul_sub,sum_sub_distrib]

theorem avg_smul (p : V → ℝ) (c : ℝ) (g : (V → Bool) → ℝ) :
    avg p (fun f => c * g f) = c * avg p g := by
  unfold avg
  simp_rw [mul_left_comm (law _ _) c, mul_sum]

theorem avg_mul (p : V → ℝ) (c : ℝ) (g : (V → Bool) → ℝ) :
    avg p (fun f => g f * c) = avg p g * c := by
  simp only [avg,← mul_assoc,sum_mul]

theorem avg_sum {ι : Type*} (p : V → ℝ) (s : Finset ι) (g : (V → Bool) → ι → ℝ) :
    avg p (fun f => ∑ i ∈ s, g f i) = ∑ i ∈ s, avg p (fun f => g f i) := by
  unfold avg
  simp_rw [mul_sum]
  rw [sum_comm]

theorem avg_congr {g h : (V → Bool) → ℝ} (a : ∀ f, g f = h f) :
    avg p g = avg p h := congrArg _ (funext a)

theorem Legal.mono (hp : Legal p) {g h : (V → Bool) → ℝ} (a : ∀ f, g f ≤ h f) :
    avg p g ≤ avg p h :=
  sum_le_sum fun f _ => mul_le_mul_of_nonneg_left (a f) (hp.nonneg f)

theorem Legal.on_support (hp : Legal p) {g h : (V → Bool) → ℝ}
    (a : ∀ f, 0 < law p f → g f ≤ h f) : avg p g ≤ avg p h := by
  apply sum_le_sum
  intro f _
  rcases (hp.nonneg f).eq_or_lt with e|e
  · rw [← e,zero_mul,zero_mul]
  exact mul_le_mul_of_nonneg_left (a f e) e.le

theorem active {f : V → Bool} (a : 0 < law p f) (hx : f x = true) : p x ≠ 0 := by
  intro h
  have z : law p f = 0 := prod_eq_zero (mem_univ x) (by simp [Draw.coin,hx,h])
  exact a.ne' z

theorem avg_prod (p : V → ℝ) (g : V → Bool → ℝ) :
    avg p (fun f => ∏ v, g v (f v)) =
      ∏ v, (p v*g v true + (1-p v)*g v false) := by
  simp only [avg,law,← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun v b => Draw.coin (p v) b * g v b)]
  simp [Draw.coin]

end

end Erdos917.Charge
