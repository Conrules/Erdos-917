import Erdos917.Replicated
import Erdos917.Capacity

/-!
# The rectangle theorem for bridge certificates

For arbitrary families of left and right witnesses, the number of missing
pairs plus the number of uncovered edges controls a product of two
one-sided quantities. The other terms measure short traces and collisions.
There are no asymptotic hypotheses in this theorem.
-/

namespace Erdos917
open Finset

variable {X Y I J : Type*} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]

private theorem block_retention {k n : ℕ} {P : I → Set X}
    {A : Fin n × I → Finset X} (ha : Balanced (copies P n) k A) :
    factor (Fintype.card X) (Fintype.card I) (n*k) ≤
      ∑ x, retention (n*k) (load A x) := by
  have h := retention_sum (k := n*k) (load A) ha.total
  rw [Fintype.card_prod, Fintype.card_fin, mul_comm n (Fintype.card I), mul_assoc,
    Nat.cast_mul (Fintype.card I)] at h
  exact h

/-- The unshifted finite product bound. If every edge has a certificate,
the `uncovered` term vanishes. Both shore sizes and row counts may be
zero. The row families may repeat, overlap or contain empty sets. -/
theorem rectangleBound (H : X → Y → Prop) {P : I → Set X} {Q : J → Set Y}
    {μ ν k : ℕ} (hp : PrivateBound P μ) (hq : PrivateBound Q ν) (hk : 0 < k) :
    capacity (Fintype.card X) (Fintype.card I) *
      capacity (Fintype.card Y) (Fintype.card J) ≤
    missing H + allowance (Fintype.card X) (Fintype.card Y) (uncovered H P Q) μ ν k := by
  refine removeShift hk ?_
  intro n hn
  obtain ⟨A,ha⟩ := exists_balanced (copies P n) k
  obtain ⟨B,hb⟩ := exists_balanced (copies Q n) k
  have main := integrateLevels H _ _ (load_le A) (load_le B) _ (replicatedLevels H hp hq ha hb)
  have scaling (a b m u v : ℕ) :
      ((n * n * loss a b m u v k : ℕ) : ℝ) =
        ((n*k : ℕ) : ℝ) * ((n*k : ℕ) : ℝ) * allowance a b m u v k := by
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, loss_eq hk]
    ring
  rw [scaling, ← mul_add] at main
  have hkk : (0 : ℝ) < ((n*k : ℕ) : ℝ) * ((n*k : ℕ) : ℝ) := by positivity
  exact (mul_le_mul (block_retention ha) (block_retention hb) (factor_nonneg _ _ _)
    (sum_nonneg fun _ _ => retention_nonneg _ _)).trans (le_of_mul_le_mul_left main hkk)

/-- With at most one row per vertex on each side, a quarter of the
rectangle must be missing, up to the two explicit error terms. -/
theorem quarterRectangle {H : X → Y → Prop} {P : I → Set X} {Q : J → Set Y}
    {μ ν k : ℕ} (hp : PrivateBound P μ) (hq : PrivateBound Q ν) (hk : 0 < k)
    (hi : Fintype.card I ≤ Fintype.card X) (hj : Fintype.card J ≤ Fintype.card Y)
    (cert : ∀ x y, H x y → Certified H P Q x y) :
    (Fintype.card X : ℝ) * Fintype.card Y / 4 ≤
      missing H + allowance (Fintype.card X) (Fintype.card Y) 0 μ ν k := by
  have half (a l : ℕ) (hl : l ≤ a) : (a : ℝ) / 2 ≤ capacity a l := by
    by_cases h : a = 0
    · simp [h,capacity]
    have hl' : (l : ℝ) ≤ a := by exact_mod_cast hl
    unfold capacity
    rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hl' (Nat.cast_nonneg a)]
  have main := rectangleBound H hp hq hk
  rw [uncovered_eq_zero cert] at main
  refine le_trans (le_of_eq ?_) ((mul_le_mul (half _ _ hi) (half _ _ hj)
    (by positivity) (capacity_nonneg _ _)).trans main)
  ring

end Erdos917
