import Erdos917.ProfileSplitFloor

/-!
# A uniform sufficient condition for the two exclusions on all rows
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
  {J D₁ D₂ : Finset V} {d₀ : V → ℕ}

theorem split_floor_all (A P Q : Finset V) (q θ : ℝ) (r : ℕ) :
    splitFloor A P Q q θ r (A.card*q) =
      P.card*(A.card*θ-(Q.card:ℝ)) + Q.card*(A.card*(1-θ)-(P.card:ℝ)) +
      min (P.card:ℝ) Q.card*(A.card*q) - P.card*(r:ℝ) := by
  unfold splitFloor
  rcases le_total (P.card:ℝ) Q.card with left|right
  · rw [min_eq_left left,max_eq_right (sub_nonpos.mpr left)]
    ring
  · rw [min_eq_right right,max_eq_left (sub_nonneg.mpr right)]
    ring

theorem Pools.split_all (h : Pools G A B C q θ P Q) (s : Parts G A B C O q θ r)
    (few : vacancies G B C <
      P.card*(A.card*θ-(Q.card:ℝ)) + Q.card*(A.card*(1-θ)-(P.card:ℝ)) +
      min (P.card:ℝ) Q.card*(A.card*q) - P.card*(r:ℝ)) :
    Anchors G A B C r := by
  have cut : RecoverCut G A B C P Q q θ r (A.card*q) := by
    right
    rw [split_floor_all]
    exact few
  apply h.recover_anchors s (Subset.refl A)
  intro x ax
  have low : (C.card:ℝ)-(hits G C x).card ≤ A.card*q := by
    have e := s.flip.rowGap_pos ax
    unfold rowGap at e
    linarith only [e]
  exact (recovered_iff.mp (cut.retain s ax low)).2

theorem RecoverCut.mass (cut : RecoverCut G A B C P Q q θ r τ)
    (s : Parts G A B C O q θ r) (sub : J ⊆ A) (pos : 0 < τ) (cap : τ ≤ A.card*q)
    (room : vacancies G J C ≤ ((J.card:ℝ)-g)*τ) :
    let W := J ∩ recovered G A B C P Q q θ r
    g ≤ W.card ∧ g*(A.card*q)+vacancies G W C ≤ W.card*(A.card*q) := by
  apply retained_mass (a := (J.card:ℝ)) (M := vacancies G J C)
    (sub_nonneg.mpr cap) (sub_lt_self _ pos) (vacancies_nonneg G _ _)
  · rw [sub_sub_cancel]
    exact cut.charge s sub
  · rw [sub_sub_cancel]
    exact room

end Erdos917.Profile
