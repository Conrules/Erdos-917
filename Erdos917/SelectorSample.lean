import Erdos917.SelectorEnergy
import Erdos917.SelectorWedge
import Erdos917.SelectorBalance

/-!
# A common sample controlling the size, conflicts and exceptional triples
-/

namespace Erdos917.Selector
open Finset SimpleGraph
open scoped Classical

noncomputable section

open Draw

variable {V : Type*} [Fintype V] {A N : V → Finset V} {R : V → V → Finset V}
  {k L : ℝ} {x y z : V} {t : ℕ}

structure Good (A : V → Finset V) (R : V → V → Finset V) (L k : ℝ)
    {I : Type*} [Fintype I] (f : I → V) (t : ℕ) : Prop where
  mass : (Fintype.card V:ℝ) ≤ 2*L^t*(core A f).card
  cost : (Fintype.card V:ℝ)*edges A R f ≤ 4*t*k*L^2*((core A f).card:ℝ)^2
  error : wedges A R f ≤ 24*(t:ℝ)^3*L^2*k^3*(L^t)^2

theorem choose_sample (I : Type*) [Fintype I] (eq : Fintype.card I = t)
    (ht : 1 ≤ t) (hL : 1 ≤ L) (hk : 1 ≤ k)
    (size : ∀ x z, ((R x z).card:ℝ) ≤ k)
    (sparse : ∀ y x, ((link A R y x).card:ℝ) ≤ 2*L*k)
    (n : 0 < Fintype.card V) (scale : (Fintype.card V:ℝ) ≤ k^2)
    (dense : 1/L*(Fintype.card V:ℝ)^2 ≤ length A) :
    ∃ f : I → V, Good A R L k f t := by
  have lp : 0 < L := by linarith
  have kp : 0 < k := by linarith
  have tp : 0 < (t:ℝ) := Nat.cast_pos.mpr ht
  have np : 0 < (Fintype.card V:ℝ) := Nat.cast_pos.mpr n
  have enough := mass_lower eq hL dense
  have pos : 0 < Fintype.card (I → V) := by rw [Fintype.card_fun]; positivity
  have high (f : I → V) : ((core A f).card:ℝ)^2 ≤ (Fintype.card V:ℝ)^2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (card_le_univ _)) 2
  have non (f : I → V) : 0 ≤ (Fintype.card V:ℝ)*edges A R f :=
    mul_nonneg np.le (sum_nonneg fun _ _ => sum_nonneg fun _ _ => Nat.cast_nonneg _)
  have first := conflict_sum eq ht hL hk size dense
  have second := wedges_sum I A hk size hL sparse n scale
  rw [eq] at second
  obtain ⟨f,mass,cost,error⟩ := balanced (by positivity) (by positivity) (by positivity)
    (by positivity) enough pos high non (wedges_nonneg A R) first second
  refine ⟨f,⟨?_,?_,?_⟩⟩
  · by_contra! small
    have u := pow_lt_pow_left₀ small (by positivity) (by decide : (2:ℕ) ≠ 0)
    linarith only [mass,u]
  · linarith only [cost]
  linarith only [error]

end

end Erdos917.Selector
