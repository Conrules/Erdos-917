import Erdos917.ProfilePathRows

/-!
# Double counting the rows that miss fewer than two positions
-/

namespace Erdos917.Profile
open Finset
open scoped Classical

open SimpleGraph Region

variable {V : Type*} {G : SimpleGraph V}
  {A B C O U W R L T : Finset V} {u v x y z p b : V}
  {r k d i j ℓ : ℕ} {q β : ℝ} {w : ℕ → V} {f : V → Fin 5}

/-- For a neighbor of p, every unit by which the number of misses
falls below two is paid for by a different exceptional position. -/
theorem charge_row (n : 1 ≤ ℓ) (G : SimpleGraph V) (A : Finset V)
    (w : ℕ → V) (p x : V) (hx : x ∈ A) :
    ((range (ℓ+1)).filter fun i => G.Adj x (w i)).card +
      2 * (if G.Adj x p then 1 else 0) ≤
      ℓ+1 + ((range (ℓ+1)).filter fun i => x ∈ exceptRows G A p ℓ w i).card := by
  let I := range (ℓ+1)
  let H := I.filter fun i => G.Adj x (w i)
  let J := I.filter fun i => x ∈ exceptRows G A p ℓ w i
  change H.card + 2 * (if G.Adj x p then 1 else 0) ≤ ℓ+1 + J.card
  have total : (I \ H).card + H.card = ℓ+1 :=
    (card_sdiff_add_card_eq_card (filter_subset _ _)).trans (card_range _)
  split_ifs with xp
  · have inJ : ∀ i ∈ I, I \ H ⊆ {i} → i ∈ J := by
      intro i im sub
      refine mem_filter.mpr ⟨im,mem_filter.mpr
        ⟨hits_iff.mpr ⟨hx,xp⟩,?_⟩⟩
      intro j hj ne
      have jm : j ∈ I := mem_range.mpr (Nat.lt_succ_of_le hj)
      by_contra bad
      exact ne (mem_singleton.mp (sub (mem_sdiff.mpr
        ⟨jm,fun h => bad (mem_filter.mp h).2⟩)))
    by_cases two : 2 ≤ (I \ H).card
    · omega
    by_cases one : (I \ H).card = 1
    · obtain ⟨i,ei⟩ := card_eq_one.mp one
      have ii : i ∈ I := (mem_sdiff.mp (show i ∈ I \ H by simp [ei])).1
      have pos := card_pos.mpr (show J.Nonempty from ⟨i,inJ i ii ei.le⟩)
      omega
    · have empty := card_eq_zero.mp (show (I \ H).card = 0 by omega)
      have sub : I ⊆ J := fun i im => inJ i im (by rw [empty]; exact empty_subset _)
      have lb := card_le_card sub
      have len : I.card = ℓ+1 := card_range _
      omega
  · omega

theorem charge_total (n : 1 ≤ ℓ) (G : SimpleGraph V) (A : Finset V)
    (w : ℕ → V) (p : V) :
    (∑ i ∈ range (ℓ+1), (hits G A (w i)).card) + 2 * (hits G A p).card ≤
      (ℓ+1) * A.card + ∑ i ∈ range (ℓ+1), (exceptRows G A p ℓ w i).card := by
  have row := sum_le_sum (s := A) (fun x hx => charge_row n G A w p x hx)
  have sub : ∀ i, exceptRows G A p ℓ w i ⊆ A :=
    fun _ => (filter_subset _ _).trans hits_sub
  have e : ∀ i, exceptRows G A p ℓ w i = A.filter (fun x => x ∈ exceptRows G A p ℓ w i) := by
    intro i
    ext x
    exact ⟨fun h => mem_filter.mpr ⟨sub i h,h⟩,fun h => (mem_filter.mp h).2⟩
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,mul_comm A.card] at row
  simp only [hits,card_filter] at row ⊢
  rw [sum_comm (s := range (ℓ+1))]
  apply le_trans row
  apply le_of_eq
  congr 1
  rw [sum_comm]
  exact sum_congr rfl fun i _ => by rw [← card_filter,← e i]

end Erdos917.Profile
