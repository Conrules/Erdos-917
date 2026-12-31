import Erdos917.ProfileEligible

/-!
# Paying three witnesses at once for selected contacts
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

theorem Probe.last_two (s : Probe G A B C O R q β r d) (pr : p ∈ R)
    (ok : Eligible G B C r U) (sub : W ⊆ C)
    (cap : (κ:ℝ) ≤ A.card*q) (cap' : (ν:ℝ) ≤ A.card*q)
    (high : 0 < (selected G B U κ p:ℝ)) (high' : 0 < (selected G C W ν p:ℝ)) :
    (selected G B U κ p:ℝ)+(selected G C W ν p:ℝ) ≤ expense G A B C q p := by
  obtain ⟨⟨y,ym⟩,cb⟩ := selected_pos high
  obtain ⟨⟨z,zm⟩,cc⟩ := selected_pos high'
  have zz := hits_mono sub zm
  have e := s.caps pr (hits_mono ok.1 ym) zz (ok.2 y (hits_sub ym) z (hits_sub zz))
  linarith only [cb,cc,cap,cap',e.1,expense_bound G A B C q p]

theorem Parts.pay_three (s : Parts G A B C O q θ r)
    (left : (α:ℝ) ≤ A.card*θ) (mid : (κ:ℝ) ≤ A.card*q) (right : (ν:ℝ) ≤ A.card*q)
    (ha : 0 < (contact G A α p:ℝ)) (hb : 0 < (selected G B U κ p:ℝ))
    (hc : 0 < (selected G C W ν p:ℝ)) :
    (contact G A α p:ℝ)+(selected G B U κ p:ℝ)+(selected G C W ν p:ℝ) ≤
      expense G A B C q p := by
  linarith only [left,mid,right,(contact_pos ha).2,(selected_pos hb).2,(selected_pos hc).2,
    mul_le_mul_of_nonneg_left s.far s.pos.le,expense_bound G A B C q p]

/-- The two smaller parts use only the contacts in U and W. Either
selected subset can be empty. -/
theorem Tested.simultaneous (s : Tested G A B C O R q θ r d) (pr : p ∈ R)
    (ok : Affordable G A B C q θ r α)
    (first : Eligible G B C r U) (second : Eligible G C B r W)
    (mid : (κ:ℝ) ≤ A.card*q) (right : (ν:ℝ) ≤ A.card*q)
    (rate : Rate A.card (A.card*q) (A.card*θ) α Ω) :
    (contact G A α p:ℝ)+(selected G B U κ p:ℝ)+(selected G C W ν p:ℝ) ≤
      Ω*expense G A B C q p+r := by
  have hi := rate.base (expense_nonneg G A B C q p) r
  have low : expense G A B C q p ≤ Ω*expense G A B C q p+r :=
    (le_add_of_nonneg_right (Nat.cast_nonneg r)).trans hi
  have rev := expense_flip G A C B q p
  rcases lt_or_ge 0 (contact G A α p:ℝ) with ha|ha
  · rcases lt_or_ge 0 (selected G B U κ p:ℝ) with hb|hb
    · rcases lt_or_ge 0 (selected G C W ν p:ℝ) with hc|hc
      · exact (s.parts.pay_three ok.1 mid right ha hb hc).trans low
      · have le := ok.1.trans (mul_le_mul_of_nonneg_left s.half s.parts.pos.le)
        linarith only [hc,s.probe.mixed pr first.1 mid le s.half rate ha hb]
    · rcases lt_or_ge 0 (selected G C W ν p:ℝ) with hc|hc
      · have le : (α:ℝ) ≤ A.card*(1-(1-θ)) := by linarith only [ok.1]
        have e := s.probe.swap.mixed pr second.1 right le (show θ ≤ 1-(1-θ) by linarith only)
          rate ha hc
        rw [rev] at e
        linarith only [e,hb]
      · linarith only [s.payment pr ok,low,hb,hc]
  · rcases lt_or_ge 0 (selected G B U κ p:ℝ) with hb|hb
    · rcases lt_or_ge 0 (selected G C W ν p:ℝ) with hc|hc
      · linarith only [s.probe.last_two pr first second.1 mid right hb hc,low,ha]
      · linarith only [s.probe.single pr first mid,hi,ha,hc]
    · have e := s.probe.swap.single pr second right
      rw [rev] at e
      linarith only [e,hi,ha,hb]

end Erdos917.Profile
