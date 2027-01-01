import Erdos917.ProfileUnrestricted
import Erdos917.ProfileWideCores
import Erdos917.ProfileThreeFunds

/-!
# A simultaneous bound for three unrestricted witness lists
-/

namespace Erdos917.Profile
open Finset
open scoped Classical

open SimpleGraph Region

variable {V : Type*} {G : SimpleGraph V}
  {A B C O U W R L T : Finset V} {u v x y z p b : V}
  {r k d i j ℓ t h n : ℕ} {q β : ℝ} {w : ℕ → V} {f : V → Fin 5}
  {α κ ν : ℕ} {Ω : ℝ}

theorem contact_reserve (high : 0 < contact G B κ p) (r : ℕ) :
    (contact G B κ p:ℝ)+r = contact G B (κ+r) p := by
  have e := selected_add (show 0 < selected G B B κ p by rwa [selected_full]) r
  simpa only [selected_full] using e

theorem contact_grow (G : SimpleGraph V) (B : Finset V) (p : V) (κ r : ℕ) :
    (contact G B κ p:ℝ) ≤ contact G B (κ+r) p := by
  simpa only [selected_full] using selected_grow G B B p κ r

theorem SpineTests.reserved (s : SpineTests G A B C O R q β r d k t h)
    (pr : p ∈ R) (half : β ≤ 1-β) (budget : d*(B.card+C.card) ≤ r*r*r)
    (left : (α:ℝ) ≤ A.card*β) (mid : (κ:ℝ)+r ≤ A.card*q) (right : (ν:ℝ)+r ≤ A.card*q)
    (rate : Rate A.card (A.card*q) (A.card*β) α Ω) :
    (contact G A α p:ℝ)+(contact G B κ p:ℝ)+(contact G C ν p:ℝ) ≤
      Ω*expense G A B C q p := by
  have e := s.simultaneous pr half budget left (κ := κ+r) (ν := ν+r)
    (by rw [Nat.cast_add]; exact mid) (by rw [Nat.cast_add]; exact right) rate
  rcases Nat.eq_zero_or_pos (contact G B κ p) with zero|hi
  · rcases Nat.eq_zero_or_pos (contact G C ν p) with zero'|hi
    · rw [zero,zero',Nat.cast_zero,add_zero,add_zero]
      exact (s.left_payment (s.tested half budget) pr left).trans
        (le_mul_of_one_le_left (expense_nonneg _ _ _ _ _ _) rate.low)
    · rw [← contact_reserve hi r] at e
      linarith only [e,contact_grow G B p κ r]
  · rw [← contact_reserve hi r] at e
    linarith only [e,contact_grow G C p ν r]

theorem SpineTests.funds (s : SpineTests G A B C O R q β r d k t h)
    (half : β ≤ 1-β) (budget : d*(B.card+C.card) ≤ r*r*r)
    (left : (α:ℝ) ≤ A.card*β) (mid : (κ:ℝ)+r ≤ A.card*q) (right : (ν:ℝ)+r ≤ A.card*q)
    (rate : Rate A.card (A.card*q) (A.card*β) α Ω) :
    (fund G A O α:ℝ)+(fund G B O κ:ℝ)+(fund G C O ν:ℝ) ≤
      Ω*(∑ p ∈ O, expense G A B C q p)+(O \ R).card*((α:ℝ)+κ+ν) := by
  have each : ∀ p ∈ R, (contact G A α p:ℝ) + (selected G B B κ p:ℝ) +
      (selected G C C ν p:ℝ) ≤ Ω*expense G A B C q p+0 := by
    intro p hp
    rw [selected_full,selected_full,add_zero]
    exact s.reserved hp half budget left mid right rate
  have e := three_funds (O := O) (zero_le_one.trans rate.low) (le_refl (0:ℝ)) each
  simpa only [selectedFund_full,mul_zero,add_zero] using e

variable [Fintype V] {η : ℝ}

theorem WideCores.funds (u : WideCores G R η d (k+3))
    (parts : Parts G A B C O q β (r+t)) (half : β ≤ 1-β)
    (ra : A ⊆ R) (rt : B ∪ C ⊆ R) (room : η * Fintype.card V ≤ r)
    (small : vacancies G B C ≤ (A.card:ℝ)^2*q)
    (budget : 2*((B ∪ C).card:ℝ) ≤ k*(A.card*q)) (scale : 1 ≤ h)
    (width : 2*(B ∪ C).card ≤ h*t) (margin : r ≤ t)
    (cost : ((B ∪ C).card:ℝ)*↑(2*r*h^k) ≤ (A.card*q)^2)
    (left : (α:ℝ) ≤ A.card*β) (mid : (κ:ℝ)+r ≤ A.card*q) (right : (ν:ℝ)+r ≤ A.card*q)
    (rate : Rate A.card (A.card*q) (A.card*β) α Ω) :
    (fund G A O α:ℝ)+(fund G B O κ:ℝ)+(fund G C O ν:ℝ) ≤
      Ω*(∑ p ∈ O, expense G A B C q p)+η*Fintype.card V*((α:ℝ)+κ+ν) := by
  have base := parts.weaken_margin (show r ≤ r+t by omega)
  have core := u.cores.test base half ra rt room
  have s : SpineTests G A B C O R q β r d k t h :=
    ⟨core.probe,parts,small,u.wide base room,budget,scale,width,margin,cost⟩
  have sub : O \ R ⊆ (univ : Finset V) \ R := by
    intro p hp
    exact mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp hp).2⟩
  have le : ((O \ R).card:ℝ) ≤ (univ \ R).card := Nat.cast_le.mpr (card_le_card sub)
  rw [card_remove (subset_univ R),card_univ] at le
  exact (s.funds half core.budget left mid right rate).trans
    (add_le_add_right (mul_le_mul_of_nonneg_right (le.trans u.cores.cost) (by positivity)) _)

end Erdos917.Profile
