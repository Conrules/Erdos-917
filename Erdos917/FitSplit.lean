import Erdos917.FitBudget

/-!
# Splitting the rectangle into the two residual charges and the rank charge
-/

namespace Erdos917.TraceFit
open Finset SimpleGraph Submodule Module
open scoped Classical

open Avoiding EdgeRows Rooted

variable {V : Type*} {G : SimpleGraph V} {X Y : Finset V} {P Q : V → V → Prop}
  {t m k r s : ℕ} {δ : ℝ}


theorem split_cost (G : SimpleGraph V) (X Y : Finset V) (P Q : V → V → Prop)
    (cover : ∀ x ∈ X, ∀ y ∈ Y, G.Adj x y → ∃ p q, Cert G X Y p q x y) :
    Avoiding.count X Y G.Adj ≤ Avoiding.count X Y (Remaining G X Y P) + Avoiding.count Y X (Remaining G Y X Q) +
      (pairs G X Y P Q).card := by
  have one (x : V) (hx : x ∈ X) (y : V) (hy : y ∈ Y) :
      (if G.Adj x y then (1:ℝ) else 0) ≤ (if Remaining G X Y P x y then 1 else 0) +
        (if Remaining G Y X Q y x then 1 else 0) + (if Covered G X Y P Q x y then 1 else 0) := by
    by_cases adj : G.Adj x y
    · obtain ⟨p,q,b⟩ := cover x hx y hy adj
      have h : Remaining G X Y P x y ∨ Remaining G Y X Q y x ∨ Covered G X Y P Q x y := by
        by_cases pb : P p x
        · by_cases qb : Q q y
          · exact .inr (.inr ⟨p,q,pb,qb,b⟩)
          exact .inr (.inl ⟨q,qb,p,b.flip⟩)
        exact .inl ⟨p,pb,q,b⟩
      split_ifs <;> first | norm_num1 <;> done | tauto
    split_ifs <;> norm_num
  have all := sum_le_sum fun x hx => sum_le_sum (one x hx)
  simp only [sum_add_distrib] at all
  rw [count_flip Y X]
  change _ ≤ _ + _ + ((((X ×ˢ Y).filter
    (fun e => Covered G X Y P Q e.1 e.2)).card : ℝ))
  rw [← count_filter X Y (Covered G X Y P Q)]
  exact all

theorem rectangle [Fintype V] (size : 0 < Fintype.card V)
    (l : Fits G X P t) (u : Fits G Y Q t)
    (a : Residual G X P m) (b : Residual G Y Q r)
    (c : TraceBound G X k) (d : TraceBound G Y s)
    (pos : 0 < δ) (fit : (m:ℝ)*(1+s) ≤ δ^2*Fintype.card V)
    (other : (r:ℝ)*(1+k) ≤ δ^2*Fintype.card V)
    (cover : ∀ x ∈ X, ∀ y ∈ Y, G.Adj x y → ∃ p q, Cert G X Y p q x y) :
    Avoiding.count X Y G.Adj ≤ 2*δ*(Fintype.card V:ℝ)^2 + 2*t*(Fintype.card V:ℝ) := by
  have bound : ((pairs G X Y P Q).card : ℝ) ≤ ((t:ℝ)+t)*Fintype.card V := by
    exact_mod_cast pairs_bound l u
  linarith only [bound,split_cost G X Y P Q cover,residual_count a d pos size fit,
    residual_count b c pos size other]

end Erdos917.TraceFit
