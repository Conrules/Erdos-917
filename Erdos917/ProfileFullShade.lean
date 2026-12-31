import Erdos917.ProfileShadeLoad

/-!
# One small exceptional set restores both color restrictions throughout a row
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
  {D H X₁ Y₁ : Finset V} {i j : Fin 5} {M m l t g : ℝ}
  {T : Finset (V × V)} {K : Finset V} {ω : V × V → ℝ} {ϕ : V → ℝ}
  {Z : V → Finset V} {L₀ : V → Prop}

/-- Either margin is enough. Both use the original degree of the row. -/
def Restores (G : SimpleGraph V) (A B C P Q : Finset V) (q : ℝ) (x : V) : Prop :=
  (P.card:ℝ) ≤ rowGap G A B x q ∨ (Q.card:ℝ) ≤ rowGap G A C x q

theorem Parts.restores_small (s : Parts G A B C O q θ r) (ax : x ∈ A)
    (small : (P.card:ℝ)+Q.card ≤ A.card*q+r) : Restores G A B C P Q q x := by
  by_contra bad
  unfold Restores at bad
  push Not at bad
  linarith only [s.rowGap_sum ax,small,bad.1,bad.2]

theorem Parts.clear_one (s : Parts G A B C O q θ r) (ax : x ∈ A) (c : Dye G x y r f)
    (t : Tints G x f r {i,j}) (di : i ≠ 4) (dj : j ≠ 4)
    (low : ((group B f j).card:ℝ) ≤ rowGap G A B x q) :
    (∀ u ∈ B, f u ≠ j) ∧ (∀ v ∈ C, f v ≠ i) := by
  have right : ∀ v ∈ C, f v ≠ i := fun v vc vi =>
    not_lt.mpr low (s.shade_load ax c t di vc vi)
  have zero : group C f i = ∅ := eq_empty_of_forall_notMem fun v h =>
    right v (group_eq.mp h).1 (group_eq.mp h).2
  refine ⟨?_,right⟩
  intro u ub uj
  have e := s.flip.shade_load ax c (tints_exchange t) dj ub uj
  rw [zero,card_empty,Nat.cast_zero] at e
  exact (not_lt.mpr (s.flip.rowGap_pos ax).le) e

theorem Parts.clear_both (s : Parts G A B C O q θ r) (ax : x ∈ A) (c : Dye G x y r f)
    (t : Tints G x f r {i,j}) (di : i ≠ 4) (dj : j ≠ 4)
    (good : Restores G A B C P Q q x)
    (avoid : (∀ u ∈ B \ P, f u ≠ j) ∧ (∀ v ∈ C \ Q, f v ≠ i)) :
    (∀ u ∈ B, f u ≠ j) ∧ (∀ v ∈ C, f v ≠ i) := by
  have cover {U W : Finset V} {k : Fin 5} (h : ∀ u ∈ U \ W, f u ≠ k) :
      ((group U f k).card:ℝ) ≤ W.card := by
    refine Nat.cast_le.mpr (card_le_card ?_)
    intro u hu
    by_contra contra
    exact h u (mem_sdiff.mpr ⟨(group_eq.mp hu).1,contra⟩) (group_eq.mp hu).2
  rcases good with gp|gq
  · exact s.clear_one ax c t di dj ((cover avoid.1).trans gp)
  · exact (s.flip.clear_one ax c (tints_exchange t) dj di ((cover avoid.2).trans gq)).symm

end Erdos917.Profile
