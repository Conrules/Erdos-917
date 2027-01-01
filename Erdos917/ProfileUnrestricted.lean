import Erdos917.ProfileSpineMargin
import Erdos917.ProfileSimultaneous

/-!
# Paying contacts on the full three parts
-/

namespace Erdos917.Profile
open Finset
open scoped Classical

open SimpleGraph Region

variable {V : Type*} {G : SimpleGraph V}
  {A B C O U W R L T : Finset V} {u v x y z p b : V}
  {r k d i j ℓ t h n : ℕ} {q β : ℝ} {w : ℕ → V} {f : V → Fin 5}
  {α κ ν : ℕ} {Ω : ℝ}

theorem SpineTests.single (s : SpineTests G A B C O R q β r d k t h)
    (pr : p ∈ R) (mid : (κ:ℝ) ≤ A.card*q) :
    (contact G B κ p:ℝ) ≤ expense G A B C q p+r := by
  rcases lt_or_ge 0 (contact G B κ p:ℝ) with high|low
  · obtain ⟨⟨y,ym⟩,cost⟩ := contact_pos high
    linarith only [s.contact_cap pr ym,cost,mid,expense_bound G A B C q p]
  · exact low.trans (add_nonneg (expense_nonneg _ _ _ _ _ _) (Nat.cast_nonneg _))

theorem SpineTests.last_two (s : SpineTests G A B C O R q β r d k t h)
    (pr : p ∈ R) (mid : (κ:ℝ) ≤ A.card*q) (right : (ν:ℝ) ≤ A.card*q)
    (hb : 0 < (contact G B κ p:ℝ)) (hc : 0 < (contact G C ν p:ℝ)) :
    (contact G B κ p:ℝ)+(contact G C ν p:ℝ) ≤ expense G A B C q p := by
  obtain ⟨ym,cb⟩ := contact_pos hb
  obtain ⟨zm,cc⟩ := contact_pos hc
  have enough : 2*((B ∪ C).card:ℝ) ≤ (↑(k+3:ℕ):ℝ)*(A.card*q) :=
    s.budget.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega))
      (mul_pos s.strong.pos s.strong.q0).le)
  have cap := s.probe.two_contacts s.ready enough s.small pr ym zm
  linarith only [cb,cc,mid,right,cap,expense_bound G A B C q p]

theorem SpineTests.tested (s : SpineTests G A B C O R q β r d k t h)
    (half : β ≤ 1-β) (budget : d*(B.card+C.card) ≤ r*r*r) :
    Tested G A B C O R q β r d :=
  ⟨s.probe.parts,s.probe.crit,half,s.probe.keepA,s.probe.keepT,
   s.probe.ready,s.probe.small,s.probe.pos,budget⟩

/-- Every actual contact is included. The two small-part prices
do not require a prescribed collection of popular vertices. -/
theorem SpineTests.simultaneous (s : SpineTests G A B C O R q β r d k t h)
    (pr : p ∈ R) (half : β ≤ 1-β) (budget : d*(B.card+C.card) ≤ r*r*r)
    (left : (α:ℝ) ≤ A.card*β)
    (mid : (κ:ℝ) ≤ A.card*q) (right : (ν:ℝ) ≤ A.card*q)
    (rate : Rate A.card (A.card*q) (A.card*β) α Ω) :
    (contact G A α p:ℝ)+(contact G B κ p:ℝ)+(contact G C ν p:ℝ) ≤
      Ω*expense G A B C q p+r := by
  have hi := rate.base (expense_nonneg G A B C q p) r
  have low : expense G A B C q p ≤ Ω*expense G A B C q p+r :=
    (le_add_of_nonneg_right (Nat.cast_nonneg r)).trans hi
  have rev := expense_flip G A C B q p
  rcases lt_or_ge 0 (contact G A α p:ℝ) with ha|ha
  · rcases lt_or_ge 0 (contact G B κ p:ℝ) with hb|hb
    · rcases lt_or_ge 0 (contact G C ν p:ℝ) with hc|hc
      · have all := s.strong.pay_three (U := B) (W := C) left mid right ha
          (by rwa [selected_full]) (by rwa [selected_full])
        rw [selected_full,selected_full] at all
        exact all.trans low
      · have le := left.trans (mul_le_mul_of_nonneg_left half s.strong.pos.le)
        have e := s.probe.mixed pr (Subset.refl B) mid le half rate ha
          (by rwa [selected_full])
        rw [selected_full] at e
        linarith only [hc,e]
    · rcases lt_or_ge 0 (contact G C ν p:ℝ) with hc|hc
      · have le : (α:ℝ) ≤ A.card*(1-(1-β)) := by linarith only [left]
        have e := s.probe.swap.mixed pr (Subset.refl C) right le
          (show β ≤ 1-(1-β) by linarith only) rate ha (by rwa [selected_full])
        rw [selected_full,rev] at e
        linarith only [e,hb]
      · linarith only [s.left_payment (s.tested half budget) pr left,low,hb,hc]
  · rcases lt_or_ge 0 (contact G B κ p:ℝ) with hb|hb
    · rcases lt_or_ge 0 (contact G C ν p:ℝ) with hc|hc
      · linarith only [s.last_two pr mid right hb hc,low,ha]
      · linarith only [s.single pr mid,hi,ha,hc]
    · have e := s.swap.single pr right
      rw [rev] at e
      linarith only [e,hi,ha,hb]

end Erdos917.Profile
