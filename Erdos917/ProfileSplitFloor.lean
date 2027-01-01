import Erdos917.ProfileRecover
import Erdos917.ProfileClippedTransfer

/-!
# Estimating the recovered rows from an affine bound on missing pairs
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

/-- Here τ is an upper bound on the missing degree of a row into C. -/
noncomputable def splitFloor (A P Q : Finset V) (q θ : ℝ) (r : ℕ) (τ : ℝ) : ℝ :=
  P.card*(A.card*θ-(Q.card:ℝ)+A.card*q-r) +
    Q.card*(A.card*(1-θ)-(P.card:ℝ)) - max ((P.card:ℝ)-Q.card) 0 * τ

theorem Parts.split_floor (s : Parts G A B C O q θ r) (ax : x ∈ A)
    (low : (C.card:ℝ)-(hits G C x).card ≤ τ) :
    splitFloor A P Q q θ r τ ≤ splitCost G A B C P Q q θ r x := by
  have a := s.rowGap_sum ax
  unfold rowGap at a
  have nn := sub_nonneg.mpr (hits_le G C x)
  have b := mul_le_mul_of_nonneg_left low (le_max_right ((P.card:ℝ)-Q.card) 0)
  have d := mul_le_mul_of_nonneg_right (le_max_left ((P.card:ℝ)-Q.card) 0) nn
  unfold splitFloor splitCost rowGap
  linarith only [b,d,mul_le_mul_of_nonneg_left a.le (Nat.cast_nonneg (α := ℝ) Q.card)]

/-- The threshold coming from the extra pair count can be used together
with the original test depending only on the size of Q. -/
def RecoverCut (G : SimpleGraph V) (A B C P Q : Finset V) (q θ : ℝ) (r : ℕ) (τ : ℝ) : Prop :=
  τ ≤ A.card*q-Q.card ∨ vacancies G B C < splitFloor A P Q q θ r τ

noncomputable def recovered (G : SimpleGraph V) (A B C P Q : Finset V)
    (q θ : ℝ) (r : ℕ) : Finset V :=
  A.filter (Recover G A B C P Q q θ r)

theorem recovered_iff : x ∈ recovered G A B C P Q q θ r ↔
    x ∈ A ∧ Recover G A B C P Q q θ r x :=
  mem_filter

theorem Pools.recovered_anchors (h : Pools G A B C q θ P Q) (s : Parts G A B C O q θ r) :
    Anchors G (recovered G A B C P Q q θ r) B C r :=
  h.recover_anchors s (fun _ m => (recovered_iff.mp m).1) (fun _ m => (recovered_iff.mp m).2)

theorem RecoverCut.retain (cut : RecoverCut G A B C P Q q θ r τ)
    (s : Parts G A B C O q θ r) (ax : x ∈ A)
    (low : (C.card:ℝ)-(hits G C x).card ≤ τ) :
    x ∈ recovered G A B C P Q q θ r := by
  apply recovered_iff.mpr
  refine ⟨ax,?_⟩
  rcases cut with base|extra
  · exact .inl (.inr (by unfold rowGap; linarith only [low,base]))
  · exact .inr (extra.trans_le (s.split_floor ax low))

theorem RecoverCut.charge (cut : RecoverCut G A B C P Q q θ r τ)
    (s : Parts G A B C O q θ r) (sub : J ⊆ A) :
    let W := J ∩ recovered G A B C P Q q θ r
    ((J.card:ℝ)-W.card)*τ + vacancies G W C ≤ vacancies G J C := by
  let W := J ∩ recovered G A B C P Q q θ r
  have sw : W ⊆ J := inter_subset_left
  have low (x : V) (m : x ∈ J \ W) : rowGap G A C x q ≤ A.card*q-τ := by
    obtain ⟨xm,no⟩ := mem_sdiff.mp m
    have gt : τ < (C.card:ℝ)-(hits G C x).card :=
      lt_of_not_ge fun e => no (mem_inter.mpr ⟨xm,cut.retain s (sub xm) e⟩)
    unfold rowGap
    linarith only [gt]
  have a := discarded_cost low
  rw [card_remove sw,sub_sub_cancel] at a
  change ((J.card:ℝ)-W.card)*τ + vacancies G W C ≤ vacancies G J C
  linarith only [a,vacancies_split (G := G) (C := C) sw]

theorem RecoverCut.transfer (cut : RecoverCut G A B C P Q q θ r τ)
    (s : Parts G A B C O q θ r) (c : ContactPlan G A P R Z) (w : V)
    (pos : 0 < τ) (cap : τ ≤ A.card*q)
    (room : A.card*(A.card*q) - vacancies G A B - clipSum G A B P R Z q w ≤
      (((A \ Z w).card:ℝ)-g)*τ) :
    let W := (A \ Z w) ∩ recovered G A B C P Q q θ r
    g ≤ W.card ∧ g*(A.card*q)+vacancies G W C ≤ W.card*(A.card*q) := by
  have ub : vacancies G (A \ Z w) C ≤ (((A \ Z w).card:ℝ)-g)*τ := by
    linarith only [room,c.transfer s w]
  have eq : A.card*q-(A.card*q-τ) = τ := sub_sub_cancel _ _
  have e := cut.charge s (show A \ Z w ⊆ A from sdiff_subset)
  apply retained_mass (a := ((A \ Z w).card:ℝ)) (M := vacancies G (A \ Z w) C)
    (sub_nonneg.mpr cap) (sub_lt_self _ pos) (vacancies_nonneg G _ _)
  · rw [eq]
    exact e
  · rw [eq]
    exact ub

end Erdos917.Profile
