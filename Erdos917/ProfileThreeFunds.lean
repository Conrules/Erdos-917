import Erdos917.ProfileReserved
import Erdos917.ProfileSelectedBound

/-!
# Total payments on three parts with one exceptional set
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

theorem three_funds (nn : 0 ≤ Ω) (ne : 0 ≤ E)
    (each : ∀ p ∈ R, (contact G A α p:ℝ)+(selected G B U κ p:ℝ)+(selected G C W ν p:ℝ) ≤
      Ω*expense G A B C q p+E) :
    (fund G A O α:ℝ)+(selectedFund G B U O κ:ℝ)+(selectedFund G C W O ν:ℝ) ≤
      Ω*(∑ p ∈ O, expense G A B C q p)+O.card*E+(O \ R).card*((α:ℝ)+κ+ν) := by
  have total (p : V) (_ : p ∈ O) :
      (contact G A α p:ℝ)+(selected G B U κ p:ℝ)+(selected G C W ν p:ℝ) ≤
        Ω*expense G A B C q p+E+if p ∉ R then ((α:ℝ)+κ+ν) else 0 := by
    by_cases hp : p ∈ R
    · rw [if_neg (not_not.mpr hp),add_zero]
      exact each p hp
    · rw [if_pos hp]
      refine le_trans ?_ (le_add_of_nonneg_left (add_nonneg
        (mul_nonneg nn (expense_nonneg _ _ _ _ _ _)) ne))
      exact add_le_add (add_le_add (Nat.cast_le.mpr (contact_le _ _ _ _))
        (Nat.cast_le.mpr ((selected_le _ _ _ _ _).trans (contact_le _ _ _ _))))
        (Nat.cast_le.mpr ((selected_le _ _ _ _ _).trans (contact_le _ _ _ _)))
  have loss : (O.filter fun p => p ∉ R) = O \ R := by
    ext p
    simp
  have e := sum_le_sum total
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_add_distrib,
    ← mul_sum,← sum_filter,loss,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul] at e
  have eq : fund G A O α = ∑ p ∈ O, contact G A α p := sum_finset_coe (contact G A α) O
  rw [eq,selectedFund_sum,selectedFund_sum,Nat.cast_sum,Nat.cast_sum,Nat.cast_sum]
  exact e

theorem Tested.funds (s : Tested G A B C O R q θ r d)
    (ok : Affordable G A B C q θ r α)
    (first : Eligible G B C r U) (second : Eligible G C B r W)
    (mid : (κ:ℝ)+r ≤ A.card*q) (right : (ν:ℝ)+r ≤ A.card*q)
    (rate : Rate A.card (A.card*q) (A.card*θ) α Ω) :
    (fund G A O α:ℝ)+(selectedFund G B U O κ:ℝ)+(selectedFund G C W O ν:ℝ) ≤
      Ω*(∑ p ∈ O, expense G A B C q p)+(O \ R).card*((α:ℝ)+κ+ν) := by
  have nn : 0 ≤ Ω := le_trans zero_le_one rate.low
  have e := three_funds (O := O) (R := R) nn (le_refl (0:ℝ))
    (fun p hp => le_trans (s.reserved hp ok first second mid right rate) (le_of_eq (add_zero _).symm))
  simpa only [mul_zero,add_zero] using e

variable [Fintype V]

theorem AllCores.funds (t : AllCores G R η d)
    (parts : Parts G A B C O q θ r) (half : θ ≤ 1-θ)
    (ra : A ⊆ R) (rt : B ∪ C ⊆ R) (room : η * Fintype.card V ≤ r)
    (ok : Affordable G A B C q θ r α)
    (first : Eligible G B C r U) (second : Eligible G C B r W)
    (mid : (κ:ℝ)+r ≤ A.card*q) (right : (ν:ℝ)+r ≤ A.card*q)
    (rate : Rate A.card (A.card*q) (A.card*θ) α Ω) :
    (fund G A O α:ℝ)+(selectedFund G B U O κ:ℝ)+(selectedFund G C W O ν:ℝ) ≤
      Ω*(∑ p ∈ O, expense G A B C q p)+η*Fintype.card V*((α:ℝ)+κ+ν) := by
  have sub : O \ R ⊆ (univ : Finset V) \ R := by
    intro p hp
    exact mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp hp).2⟩
  have le : ((O \ R).card:ℝ) ≤ (univ \ R).card := Nat.cast_le.mpr (card_le_card sub)
  rw [card_remove (subset_univ R),card_univ] at le
  exact ((t.test parts half ra rt room).funds ok first second mid right rate).trans
    (add_le_add_right (mul_le_mul_of_nonneg_right (le.trans t.cost) (by positivity)) _)

/-- A cost coefficient of one with the full first threshold. -/
theorem AllCores.unit_funds (t : AllCores G R η d)
    (parts : Parts G A B C O q θ r) (half : θ ≤ 1-θ)
    (ra : A ⊆ R) (rt : B ∪ C ⊆ R) (room : η * Fintype.card V ≤ r)
    (low : vacancies G B C + 2*r*((B.card:ℝ)+C.card) ≤ (A.card:ℝ)^2*q)
    (first : Eligible G B C r U) (second : Eligible G C B r W)
    (left : (α:ℝ) ≤ A.card*θ) (mid : (κ:ℝ)+r ≤ A.card*q) (right : (ν:ℝ)+r ≤ A.card*q)
    (range : 2*q+θ ≤ 1) :
    (fund G A O α:ℝ)+(selectedFund G B U O κ:ℝ)+(selectedFund G C W O ν:ℝ) ≤
      (∑ p ∈ O, expense G A B C q p)+η*Fintype.card V*((α:ℝ)+κ+ν) := by
  have rate : Rate A.card (A.card*q) (A.card*θ) α 1 := by
    apply unit_rate
    left
    linarith only [left,mul_le_mul_of_nonneg_left range parts.pos.le]
  have e := t.funds parts half ra rt room (affordable_full low left parts.far)
    first second mid right rate
  rw [one_mul] at e
  exact e

end Erdos917.Profile
