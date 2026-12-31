import Erdos917.ProfileSubrect
import Erdos917.ProfileProbe

/-!
# Testing contacts in a subset while pricing the full degree
-/

namespace Erdos917.Profile
open Finset
open scoped Classical

open SimpleGraph Region

variable {V : Type*} {G : SimpleGraph V}
  {A B C O U W R L P Q X Y X₀ Y₀ : Finset V} {u v x y z p a b : V}
  {r k h s n d α μ : ℕ} {q θ β δ E τ η : ℝ}
  {w : V} {F : V → V → V → Fin 5} {f : V → Fin 5}

/-- A witness is paid only when it meets the specified subset U. -/
noncomputable def selected (G : SimpleGraph V) (A U : Finset V) (α : ℕ) (p : V) :=
  if (hits G U p).Nonempty then contact G A α p else 0

noncomputable def selectedFund (G : SimpleGraph V) (A U O : Finset V) (α : ℕ) :=
  ∑ i : O, selected G A U α i.val

theorem selected_le (G : SimpleGraph V) (A U : Finset V) (α : ℕ) (p : V) :
    selected G A U α p ≤ contact G A α p := by
  unfold selected
  split
  · exact le_rfl
  · exact Nat.zero_le _

theorem selected_mono (s : U ⊆ W) : selected G A U α p ≤ selected G A W α p := by
  by_cases h : (hits G U p).Nonempty
  · rw [selected,selected,if_pos h,if_pos (h.mono (hits_mono s))]
  · rw [selected,if_neg h]
    exact Nat.zero_le _

theorem selected_full (G : SimpleGraph V) (A : Finset V) (α : ℕ) (p : V) :
    selected G A A α p = contact G A α p := by
  by_cases h : (hits G A p).Nonempty
  · exact if_pos h
  · rw [selected,if_neg h,contact,near_hits,if_neg (mt card_pos.mp h)]

theorem selectedFund_mono (s : U ⊆ W) :
    selectedFund G A U O α ≤ selectedFund G A W O α :=
  sum_le_sum fun _ _ => selected_mono s

theorem selectedFund_full (G : SimpleGraph V) (A O : Finset V) (α : ℕ) :
    selectedFund G A A O α = fund G A O α := by
  simp only [selectedFund,fund,selected_full]

theorem selectedFund_sum (G : SimpleGraph V) (A U O : Finset V) (α : ℕ) :
    selectedFund G A U O α = ∑ p ∈ O, selected G A U α p :=
  sum_finset_coe (selected G A U α) O

theorem selectedFund_clip (G : SimpleGraph V) (A U O : Finset V) (α : ℕ) :
    ∑ i : O, min α (selected G A U α i.val) = selectedFund G A U O α := by
  refine sum_congr rfl fun i _ => min_eq_right ?_
  exact (selected_le _ _ _ _ _).trans (contact_le _ _ _ _)

theorem contact_pos (high : 0 < (contact G A α p:ℝ)) :
    (hits G A p).Nonempty ∧ (contact G A α p:ℝ) + (hits G A p).card ≤ α := by
  rw [contact,near_hits] at high ⊢
  split at high
  · next h =>
    rw [if_pos h]
    have lt := Nat.lt_of_sub_pos (Nat.cast_pos.mp high)
    rw [Nat.cast_sub lt.le]
    exact ⟨card_pos.mp h,by linarith only⟩
  · simp at high

theorem selected_pos (high : 0 < (selected G A U α p:ℝ)) :
    (hits G U p).Nonempty ∧ (selected G A U α p:ℝ) + (hits G A p).card ≤ α := by
  have h : (hits G U p).Nonempty := by
    by_contra no
    rw [selected,if_neg no] at high
    simp at high
  rw [selected,if_pos h] at high ⊢
  exact ⟨h,(contact_pos high).2⟩

end Erdos917.Profile
