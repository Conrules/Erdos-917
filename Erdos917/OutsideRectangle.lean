import Erdos917.OutsideProfile
import Erdos917.OutsideMean
import Erdos917.OutsideRank

/-!
# Three ways to witness an edge of the rectangle
-/

namespace Erdos917.Avoiding
open Finset SimpleGraph EdgeRows Rooted
open scoped Classical

variable {V : Type*} {G : SimpleGraph V} {X Y B : Finset V} {m k : ℕ} {v : V} {δ : ℝ}

noncomputable def count (X Y : Finset V) (f : V → V → Prop) : ℝ :=
  ∑ x ∈ X, ∑ y ∈ Y, if f x y then (1:ℝ) else 0

theorem count_filter (X Y : Finset V) (f : V → V → Prop) :
    count X Y f = (((X ×ˢ Y).filter (fun e => f e.1 e.2)).card : ℝ) := by
  rw [← sum_boole,sum_product]
  rfl

theorem count_flip (X Y : Finset V) (f : V → V → Prop) :
    count X Y f = count Y X (fun y x => f x y) := by
  unfold count
  rw [sum_comm]

theorem count_left (G : SimpleGraph V) (X Y B : Finset V) :
    count X Y (Left G X Y B) = ∑ y ∈ Y, ((targets G X Y B y).card : ℝ) := by
  rw [count_flip]
  simp only [count,sum_boole,targets]

theorem account (G : SimpleGraph V) (X Y B : Finset V)
    (cover : ∀ x ∈ X, ∀ y ∈ Y, G.Adj x y → ∃ p q, Cert G X Y p q x y) :
    count X Y G.Adj ≤ count X Y (Left G X Y B) + count Y X (Left G Y X B) +
      (internalTargets G X Y B).card := by
  have one (x : V) (hx : x ∈ X) (y : V) (hy : y ∈ Y) :
      (if G.Adj x y then (1:ℝ) else 0) ≤ (if Left G X Y B x y then 1 else 0) +
        (if Left G Y X B y x then 1 else 0) + (if Both G X Y B x y then 1 else 0) := by
    by_cases adj : G.Adj x y
    · obtain ⟨p,q,b⟩ := cover x hx y hy adj
      have h : Left G X Y B x y ∨ Left G Y X B y x ∨ Both G X Y B x y := by
        by_cases pb : p ∈ B
        · by_cases qb : q ∈ B
          · exact .inr (.inr ⟨p,pb,q,qb,b⟩)
          exact .inr (.inl ⟨q,qb,p,b.flip⟩)
        exact .inl ⟨p,pb,q,b⟩
      split_ifs <;> first | norm_num1 <;> done | tauto
    split_ifs <;> norm_num
  have all := sum_le_sum fun x hx => sum_le_sum (one x hx)
  simp only [sum_add_distrib] at all
  rw [count_flip Y X]
  change _ ≤ _ + _ + ((((X ×ˢ Y).filter
    (fun e => Both G X Y B e.1 e.2)).card : ℝ))
  rw [← count_filter X Y (Both G X Y B)]
  exact all

theorem rectangle [Fintype V] (vx : v ∉ X) (vy : v ∉ Y)
    (left : Profile G B X m k) (right : Profile G B Y m k)
    (pos : 0 < δ) (fit : (m:ℝ)*(1+k) ≤ δ^2*Fintype.card V)
    (cover : ∀ x ∈ X, ∀ y ∈ Y, G.Adj x y → ∃ p q, Cert G X Y p q x y) :
    count X Y G.Adj ≤ 2*δ*(Fintype.card V:ℝ)^2 + 3*B.card*(Fintype.card V:ℝ) := by
  let : Nonempty V := ⟨v⟩
  have size : 0 < Fintype.card V := Fintype.card_pos
  have a := account G X Y B cover
  rw [count_left,count_left] at a
  have b : ((internalTargets G X Y B).card : ℝ) ≤ 3*B.card*(Fintype.card V:ℝ) := by
    exact_mod_cast both_count vx vy G B
  linarith only [a,b,left_count left.off right.all pos size fit,
    left_count right.off left.all pos size fit]

end Erdos917.Avoiding
