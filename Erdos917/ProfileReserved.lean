import Erdos917.ProfileSimultaneous

/-!
# Removing the per-vertex error by reserving a margin
-/

namespace Erdos917.Profile
open Finset
open scoped Classical

open SimpleGraph Region

variable {V : Type*} {G : SimpleGraph V}
  {A B C O U W R L P Q X Y X₀ Y₀ : Finset V} {u v x y z p a b : V}
  {r k h s n d α μ : ℕ} {q θ β δ E τ η : ℝ}
  {w : V} {F : V → V → V → Fin 5} {f : V → Fin 5}
  {Ω : ℝ} {κ ν : ℕ}

theorem selected_grow (G : SimpleGraph V) (B U : Finset V) (p : V) (κ r : ℕ) :
    (selected G B U κ p:ℝ) ≤ selected G B U (κ+r) p := by
  apply Nat.cast_le.mpr
  simp only [selected,contact]
  split
  · split
    · exact Nat.sub_le_sub_right (Nat.le_add_right _ _) _
    · exact le_rfl
  · exact le_rfl

theorem selected_add (high : 0 < selected G B U κ p) (r : ℕ) :
    (selected G B U κ p:ℝ)+r = selected G B U (κ+r) p := by
  rw [← Nat.cast_add]
  congr 1
  simp only [selected,contact] at high ⊢
  split at high
  · next m =>
    rw [if_pos m,if_pos m]
    split at high
    · next k =>
      rw [if_pos k,if_pos k]
      omega
    · exact absurd high (lt_irrefl _)
  · exact absurd high (lt_irrefl _)

/-- Reserving r units at the smaller parts removes the additive error
at every tested point. -/
theorem Tested.reserved (s : Tested G A B C O R q θ r d) (pr : p ∈ R)
    (ok : Affordable G A B C q θ r α)
    (first : Eligible G B C r U) (second : Eligible G C B r W)
    (mid : (κ:ℝ)+r ≤ A.card*q) (right : (ν:ℝ)+r ≤ A.card*q)
    (rate : Rate A.card (A.card*q) (A.card*θ) α Ω) :
    (contact G A α p:ℝ)+(selected G B U κ p:ℝ)+(selected G C W ν p:ℝ) ≤
      Ω*expense G A B C q p := by
  have e := s.simultaneous pr ok first second (κ := κ+r) (ν := ν+r)
    (by rw [Nat.cast_add]; exact mid) (by rw [Nat.cast_add]; exact right) rate
  rcases Nat.eq_zero_or_pos (selected G B U κ p) with zero|hi
  · rcases Nat.eq_zero_or_pos (selected G C W ν p) with zero'|hi
    · rw [zero,zero',Nat.cast_zero,add_zero,add_zero]
      exact (s.payment pr ok).trans (le_mul_of_one_le_left (expense_nonneg _ _ _ _ _ _) rate.low)
    · rw [← selected_add hi r] at e
      linarith only [e,selected_grow G B U p κ r]
  · rw [← selected_add hi r] at e
    linarith only [e,selected_grow G C W p ν r]

end Erdos917.Profile
