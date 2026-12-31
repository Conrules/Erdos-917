import Erdos917.SelectorCost

/-!
# The sum of squared sample sizes and the total conflict count
-/

namespace Erdos917.Selector
open Finset SimpleGraph
open scoped Classical

noncomputable section

open Draw

variable {I : Type*} [Fintype I] {V : Type*} [Fintype V] {A N : V → Finset V} {R : V → V → Finset V}
  {k L : ℝ} {x y z : V} {t : ℕ}

theorem mass_lower (eq : Fintype.card I = t) (hL : 1 ≤ L)
    (dense : 1/L*(Fintype.card V:ℝ)^2 ≤ length A) :
    (Fintype.card (I → V):ℝ)*(Fintype.card V:ℝ)^2 ≤
      (L^t)^2*∑ f : I → V, ((core A f).card:ℝ)^2 := by
  have lp : 0 < L := by linarith
  have nn : ∀ z ∈ univ, 0 ≤ co A z := fun _ _ => Nat.cast_nonneg _
  have r : 0 ≤ (1/L)^2*(Fintype.card V:ℝ) := by positivity
  have low := moments r nn (initial (by positivity) dense) t
  rw [card_univ,Fintype.card_prod,Nat.cast_mul,mul_pow,← pow_mul,mul_comm 2,pow_mul,
    div_pow,one_pow] at low
  rw [energy,Fintype.card_fun,Nat.cast_pow,eq]
  field_simp at low
  linarith only [low]

theorem conflict_sum (eq : Fintype.card I = t) (ht : 1 ≤ t) (hL : 1 ≤ L) (hk : 1 ≤ k)
    (size : ∀ x z, ((R x z).card:ℝ) ≤ k)
    (dense : 1/L*(Fintype.card V:ℝ)^2 ≤ length A) :
    (∑ f : I → V, (Fintype.card V:ℝ)*edges A R f) ≤
      t*k*L^2*∑ f : I → V, ((core A f).card:ℝ)^2 := by
  have lp : 0 < L := by linarith
  have kp : 0 < k := by linarith
  have nn : ∀ z ∈ univ, 0 ≤ co A z := fun _ _ => Nat.cast_nonneg _
  have r : 0 ≤ (1/L)^2*(Fintype.card V:ℝ) := by positivity
  have step := successive r nn (initial (by positivity) dense) t 1 ht
  rw [pow_one] at step
  field_simp at step
  have total := degree_estimate I A size
  rw [eq] at total
  rw [← mul_sum,energy,eq]
  unfold edges
  linarith only [mul_le_mul_of_nonneg_left total (Nat.cast_nonneg (Fintype.card V)),
    mul_le_mul_of_nonneg_left step (by positivity : 0 ≤ (t:ℝ)*k)]

end

end Erdos917.Selector
