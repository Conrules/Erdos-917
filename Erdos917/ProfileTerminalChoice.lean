import Erdos917.ProfileSpine

/-!
# Choosing the last vertex after fixing all earlier tests
-/

namespace Erdos917.Profile
open Finset
open scoped Classical

open SimpleGraph Region

variable {V : Type*} {G : SimpleGraph V}
  {A B C O U W R L T : Finset V} {u v x y z p b : V}
  {r k d i j ℓ t h n : ℕ} {q β : ℝ} {w : ℕ → V} {f : V → Fin 5}

noncomputable def before (G : SimpleGraph V) (B C : Finset V) (y : V) (ℓ : ℕ) : Finset V :=
  B.filter (Earlier G (B ∪ C) y ℓ)

theorem WideReady.columns (ok : WideReady G A T R r k)
    (sub : L ⊆ R) (size : L.card ≤ k) (m : W ⊆ T) :
    (∑ z ∈ W, tally A (fun x => Fails G r L x z)) ≤ r*r := by
  rw [tally_flip]
  have e := ok.restrict m L sub size
  simp only [tally,card_filter,sum_product] at e ⊢
  exact e

theorem Terminal.history (e : Terminal G B C W y b ℓ r h)
    (pos : 1 ≤ h) (width : 2*B.card ≤ h*t) :
    2*(∑ z ∈ hits G W b, (hits G (before G B C y ℓ) z).card) ≤
      (hits G W b).card*t := by
  let D := before G B C y ℓ
  let S := hits G W b
  have eq : (∑ z ∈ S, (hits G D z).card) = ∑ u ∈ D, (hits G S u).card := by
    have q := between_swap G S D
    unfold between at q
    exact_mod_cast q
  have localBound : ∀ u ∈ D, h*(hits G S u).card ≤ S.card := by
    intro u um
    obtain ⟨ub,early⟩ := mem_filter.mp um
    exact (Nat.mul_le_mul_left _ (card_le_card (hits_mono hits_sub))).trans
      (e.small u ub early).le
  have sum := sum_le_sum localBound
  rw [← mul_sum,sum_const,smul_eq_mul] at sum
  have sz : 2*D.card ≤ h*t :=
    (Nat.mul_le_mul_left 2 (card_le_card (show D ⊆ B from filter_subset _ _))).trans width
  change 2*(∑ z ∈ S, (hits G D z).card) ≤ S.card*t
  rw [eq]
  apply le_of_mul_le_mul_left _ (show 0 < h from pos)
  linarith only [sum,Nat.mul_le_mul_right S.card sz]

theorem Terminal.choose (e : Terminal G B C W y b ℓ r h)
    (ok : WideReady G A (B ∪ C) R r k) (sub : L ⊆ R) (size : L.card ≤ k) (wc : W ⊆ C)
    (pos : 1 ≤ h) (width : 2*B.card ≤ h*t) (margin : r ≤ t) :
    ∃ z ∈ hits G W b, (hits G (before G B C y ℓ) z).card ≤ t ∧
      tally A (fun x => Fails G r L x z) ≤ t := by
  let S := hits G W b
  let F := fun z => tally A (fun x => Fails G r L x z)
  let E := fun z => (hits G (before G B C y ℓ) z).card
  have h₁ : (∑ z ∈ S, F z) ≤ r*r :=
    ok.columns sub size (hits_sub.trans (wc.trans subset_union_right))
  have h₂ : 2*(∑ z ∈ S, E z) ≤ S.card*t := e.history pos width
  have h₃ : 2*r*r ≤ S.card*t := Nat.mul_le_mul e.many.le margin
  have all : (∑ z ∈ S, (E z + F z)) ≤ S.card*t := by
    rw [sum_add_distrib]
    linarith only [h₁,h₂,h₃]
  obtain ⟨z,zm,le⟩ : ∃ z ∈ S, E z + F z ≤ t := by
    by_contra! high
    have existsS : S.Nonempty := card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) e.many)
    have more := sum_lt_sum_of_nonempty existsS high
    rw [sum_const,smul_eq_mul] at more
    exact more.not_ge all
  exact ⟨z,zm,(Nat.le_add_right _ _).trans le,(Nat.le_add_left _ _).trans le⟩

end Erdos917.Profile
