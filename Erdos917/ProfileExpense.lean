import Erdos917.ProfilePathCost

/-!
# Paying a witness with a single contact in the largest part
-/

namespace Erdos917.Profile
open Finset
open scoped Classical

open SimpleGraph Region

variable {V : Type*} {G : SimpleGraph V}
  {A B C O U W R L P Q X Y X₀ Y₀ : Finset V} {u v x y z p a b : V}
  {r k h s n d α : ℕ} {q θ β δ E τ : ℝ}
  {w : V} {F : V → V → V → Fin 5} {f : V → Fin 5}

/-- Positive degree deficit relative to half the size of the core. -/
noncomputable def expense (G : SimpleGraph V) (A B C : Finset V) (q : ℝ) (p : V) :=
  max 0 ((A.card:ℝ)*(1+q) - (hits G A p).card - (hits G B p).card - (hits G C p).card)

theorem expense_nonneg (G : SimpleGraph V) (A B C : Finset V) (q : ℝ) (p : V) :
    0 ≤ expense G A B C q p := le_max_left _ _

/-- The allowance d is for a fixed set of up to four vertices.
The margin r is in vertices and may be larger than the original
exception allowance of the deletion coloring. -/
structure Tested (G : SimpleGraph V) (A B C O R : Finset V) (q θ : ℝ) (r d : ℕ) : Prop where
  parts : Parts G A B C O q θ r
  crit : EdgeCritical G 5
  half : θ ≤ 1-θ
  keepA : A ⊆ R
  keepT : B ∪ C ⊆ R
  ready : Ready G A (B ∪ C) R r d
  small : d ≤ r*r
  pos : 0 < r
  budget : d*(B.card+C.card) ≤ r*r*r

theorem Tested.guarded (s : Tested G A B C O R q θ r d) (hp : p ∈ R)
    (am : a ∈ hits G A p) (big : B.card < (hits G B p).card+(hits G C p).card) :
    Guard G A B C O R q θ r d p a := by
  have small : (C.card:ℝ) ≤ B.card := by
    linarith only [s.parts.side,s.parts.other,mul_le_mul_of_nonneg_left s.half s.parts.pos.le]
  have cb : C.card ≤ B.card := by exact_mod_cast small
  obtain ⟨aa,ap⟩ := hits_iff.mp am
  exact ⟨s.parts,s.crit,s.ready,s.small,s.pos,s.keepT,hp,s.keepA aa,aa,ap.symm,
    big,cb.trans_lt big⟩

theorem Tested.full (s : Tested G A B C O R q θ r d) (hp : p ∈ R)
    (am : a ∈ hits G A p)
    (low : vacancies G B C + 2*r*((B.card:ℝ)+C.card) ≤ (A.card:ℝ)^2*q) :
    (hits G B p).card+(hits G C p).card ≤ B.card := by
  by_contra! many
  exact not_lt.mpr low ((s.guarded hp am many).path_strict s.budget)

/-- The first alternative permits all thresholds up to |A| q
independently of the number of missing pairs. -/
def Affordable (G : SimpleGraph V) (A B C : Finset V) (q θ : ℝ) (r : ℕ) (τ : ℝ) : Prop :=
  τ ≤ A.card*θ ∧
  (τ ≤ A.card*q ∨
    vacancies G B C + 2*r*((B.card:ℝ)+C.card) ≤
      (A.card:ℝ)^2*q + A.card*(1-θ-q)*(A.card*θ-τ))

theorem Tested.threshold (s : Tested G A B C O R q θ r d) (hp : p ∈ R)
    (am : a ∈ hits G A p) (ok : Affordable G A B C q θ r τ) :
    ((hits G B p).card:ℝ)+(hits G C p).card+τ ≤ A.card*(1+q) := by
  by_cases le : (hits G B p).card+(hits G C p).card ≤ B.card
  · have e : ((hits G B p).card:ℝ)+(hits G C p).card ≤ B.card := by exact_mod_cast le
    linarith only [ok.1,e,s.parts.side]
  have g := s.guarded hp am (lt_of_not_ge le)
  have universal : ((hits G B p).card:ℝ)+(hits G C p).card ≤ A.card := by
    linarith only [g.below_C,g.flip.below_C,Nat.cast_nonneg (α := ℝ) r]
  rcases ok.2 with u|u
  · linarith only [universal,u]
  rcases lt_or_eq_of_le s.parts.le with strong|eq
  · have scale := mul_pos s.parts.pos
      (show 0 < 1-θ-q by linarith only [s.half,strong])
    have b := g.path_linear s.budget s.half
    have cmp : ((hits G B p).card:ℝ)+(hits G C p).card-B.card ≤ A.card*θ-τ := by
      apply le_of_mul_le_mul_left _ scale
      linarith only [b,u]
    linarith only [s.parts.side,cmp]
  · have u' : τ ≤ A.card*q := eq.symm ▸ ok.1
    linarith only [universal,u']

theorem Tested.payment (s : Tested G A B C O R q θ r d) (hp : p ∈ R)
    (ok : Affordable G A B C q θ r α) :
    (contact G A α p:ℝ) ≤ expense G A B C q p := by
  rw [contact,near_hits]
  split
  · next h =>
    obtain ⟨a,am⟩ := card_pos.mp h
    rcases le_total (hits G A p).card α with le|le
    · rw [Nat.cast_sub le]
      exact le_trans (by linarith only [s.threshold hp am ok]) (le_max_right _ _)
    · rw [Nat.sub_eq_zero_of_le le,Nat.cast_zero]
      exact expense_nonneg _ _ _ _ _ _
  · rw [Nat.cast_zero]
    exact expense_nonneg _ _ _ _ _ _

end Erdos917.Profile
