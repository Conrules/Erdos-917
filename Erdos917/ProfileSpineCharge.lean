import Erdos917.ProfileSpineRows

/-!
# Counting the additional exception at the variable endpoint
-/

namespace Erdos917.Profile
open Finset
open scoped Classical

open SimpleGraph Region

variable {V : Type*} {G : SimpleGraph V}
  {A B C O U W R L T : Finset V} {u v x y z p b : V}
  {r k d i j ℓ t h n : ℕ} {q β : ℝ} {w : ℕ → V} {f : V → Fin 5}

theorem charge_omission (n : 1 ≤ ℓ) (G : SimpleGraph V) (A : Finset V)
    (w : ℕ → V) (p x : V) (hx : x ∈ A) (F : V → Prop)
    (full : (∀ i ≤ ℓ, G.Adj x (w i)) → F x) :
    ((range (ℓ+1)).filter fun i => G.Adj x (w i)).card +
      (if G.Adj x p then 1 else 0) ≤
      ℓ + ((range (ℓ+1)).filter fun i => x ∈ exceptRows G A p ℓ w i).card +
      (if F x then 1 else 0) := by
  have h := charge_row n G A w p x hx
  by_cases xp : G.Adj x p
  · rw [if_pos xp] at h ⊢
    omega
  rw [if_neg xp] at h ⊢
  by_cases fx : F x
  · rw [if_pos fx]
    omega
  · rw [if_neg fx]
    have small : ((range (ℓ+1)).filter fun i => G.Adj x (w i)).card < ℓ+1 := by
      apply lt_of_lt_of_eq _ (card_range (ℓ+1))
      apply card_lt_card
      refine ⟨filter_subset _ _,?_⟩
      intro sub
      exact fx (full fun i hi => (mem_filter.mp (sub (mem_range.mpr (Nat.lt_succ_of_le hi)))).2)
    omega

theorem charge_omission_sum (n : 1 ≤ ℓ) (G : SimpleGraph V) (A : Finset V)
    (w : ℕ → V) (p : V) (F : V → Prop)
    (full : ∀ x ∈ A, (∀ i ≤ ℓ, G.Adj x (w i)) → F x) :
    (∑ i ∈ range (ℓ+1), (hits G A (w i)).card) + (hits G A p).card ≤
      ℓ*A.card + (∑ i ∈ range (ℓ+1), (exceptRows G A p ℓ w i).card) + tally A F := by
  have row := sum_le_sum (s := A) (fun x hx => charge_omission n G A w p x hx F (full x hx))
  have sub : ∀ i, exceptRows G A p ℓ w i ⊆ A :=
    fun _ => (filter_subset _ _).trans hits_sub
  have e : ∀ i, exceptRows G A p ℓ w i = A.filter (fun x => x ∈ exceptRows G A p ℓ w i) := by
    intro i
    ext x
    exact ⟨fun h => mem_filter.mpr ⟨sub i h,h⟩,fun h => (mem_filter.mp h).2⟩
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,mul_comm A.card] at row
  simp only [hits,tally,card_filter] at row ⊢
  rw [sum_comm (s := range (ℓ+1))]
  apply le_trans row
  apply le_of_eq
  congr 2
  rw [sum_comm]
  exact sum_congr rfl fun i _ => by rw [← card_filter,← e i]

theorem extended_sum (G : SimpleGraph V) (A : Finset V) (w : ℕ → V) (ℓ : ℕ) (z : V) :
    (∑ i ∈ range (ℓ+1+1), (hits G A (extendLine w ℓ z i)).card) =
      (∑ i ∈ range (ℓ+1), (hits G A (w i)).card) + (hits G A z).card := by
  rw [sum_range_succ]
  apply congrArg₂ (· + ·)
  · exact sum_congr rfl fun i hi => by
      simp only [extendLine,if_pos (Nat.le_of_lt_succ (mem_range.mp hi))]
  · simp [extendLine]

end Erdos917.Profile
