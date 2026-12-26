import Erdos917.Integrate
import Mathlib.Tactic.FieldSimp

/-!
# A product bound for bridge certificates

For a fixed list length `k`, the finite threshold argument has a
one-unit shift in each denominator. This version uses each row once.
-/

namespace Erdos917
open Finset

/-- Contribution of one shore to the finite product bound. -/
noncomputable def factor (a l k : ℕ) : ℝ :=
  (k : ℝ) * (a : ℝ) ^ 2 / (((k : ℝ) + 1) * a + (l : ℝ) * k)

theorem factor_nonneg (a l k : ℕ) : 0 ≤ factor a l k := by
  unfold factor
  positivity

/-- The uniform counting error after averaging. -/
noncomputable def allowance (a b m μ ν k : ℕ) : ℝ :=
  (m : ℝ) + (2 * k * (μ : ℝ) * b + a * (2 * k * (ν : ℝ))) + 2 * a * (b : ℝ) / k

theorem loss_eq {k : ℕ} (hk : 0 < k) (a b m μ ν : ℕ) :
    (loss a b m μ ν k : ℝ) = (k : ℝ) * k * allowance a b m μ ν k := by
  unfold loss allowance
  push_cast
  field_simp

variable {X Y I J : Type*} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]

/-- A finite product bound for arbitrary witness families. It applies
also when some edges have no certificate. -/
theorem finiteProduct (H : X → Y → Prop) {P : I → Set X} {Q : J → Set Y}
    {μ ν k : ℕ} (hp : PrivateBound P μ) (hq : PrivateBound Q ν) (hk : 0 < k) :
    factor (Fintype.card X) (Fintype.card I) k *
      factor (Fintype.card Y) (Fintype.card J) k ≤
    missing H + allowance (Fintype.card X) (Fintype.card Y) (uncovered H P Q) μ ν k := by
  obtain ⟨A,ha⟩ := exists_balanced P k
  obtain ⟨B,hb⟩ := exists_balanced Q k
  have main := integrateLevels H _ _ (load_le A) (load_le B) _ (layerBound H hp hq ha hb)
  rw [loss_eq hk, ← mul_add] at main
  have hkk : (0 : ℝ) < (k : ℝ) * k := by positivity
  have la := retention_sum (k := k) (load A) ha.total
  have lb := retention_sum (k := k) (load B) hb.total
  rw [Nat.cast_mul] at la lb
  exact (mul_le_mul la lb (factor_nonneg _ _ _)
    (sum_nonneg fun _ _ => retention_nonneg _ _)).trans (le_of_mul_le_mul_left main hkk)

end Erdos917
