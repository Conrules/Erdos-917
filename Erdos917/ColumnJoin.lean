import Erdos917.ColumnRemainder
import Erdos917.CrossingAbundance

/-!
# Splitting available rectangles into two rank charges and one residual charge
-/

namespace Erdos917.ColumnElim
open Finset Module Submodule
open scoped Classical

open TraceFit Rooted Avoiding EdgeRows

variable {V : Type*} {G F : SimpleGraph V} {X Y : Finset V}
  {P Q : V → V → Prop} {b r m k t : ℕ} {x y p q : V}
  {U : Fin r → V × Fin b → ℚ}
  [Fintype V] {δ ε : ℝ}

open Crossing

omit [Fintype V] in
theorem split_rectangle (P Q : V → V → Prop) (cover : Available G X Y) :
    Avoiding.count X Y G.Adj ≤
      (pairs G X Y P (fun _ _ => True)).card +
      ((pairs G Y X Q (fun _ _ => True)).card : ℝ) + Avoiding.count X Y (Bare G X Y P Q) := by
  let all : V → V → Prop := fun _ _ => True
  have one (x : V) (hx : x ∈ X) (y : V) (hy : y ∈ Y) :
      (if G.Adj x y then (1 : ℝ) else 0) ≤
        (if Covered G X Y P all x y then 1 else 0) +
        (if Covered G Y X Q all y x then 1 else 0) +
        (if Bare G X Y P Q x y then 1 else 0) := by
    by_cases adj : G.Adj x y
    · obtain ⟨p,q,e⟩ := cover x hx y hy adj
      have test : Covered G X Y P all x y ∨ Covered G Y X Q all y x ∨ Bare G X Y P Q x y := by
        by_cases px : P p x
        · exact .inl ⟨p,q,px,trivial,e⟩
        by_cases qy : Q q y
        · exact .inr (.inl ⟨q,p,qy,trivial,e.flip⟩)
        exact .inr (.inr ⟨p,px,q,qy,e⟩)
      split_ifs <;> first | norm_num1 <;> done | tauto
    split_ifs <;> norm_num
  have h := sum_le_sum fun x hx => sum_le_sum (one x hx)
  simp only [sum_add_distrib] at h
  change Avoiding.count X Y G.Adj ≤ Avoiding.count X Y (Covered G X Y P all) +
    Avoiding.count X Y (fun x y => Covered G Y X Q all y x) +
    Avoiding.count X Y (Bare G X Y P Q) at h
  rw [count_flip X Y (fun x y => Covered G Y X Q all y x), count_filter X Y (Covered G X Y P all),
    count_filter Y X (Covered G Y X Q all)] at h
  exact h

theorem pairs_real (left : Fits G X P t) (right : TraceBound G Y m)
    (k : ℕ) :
    (k:ℝ) * (pairs G X Y P (fun _ _ => True)).card ≤
      k * (((k:ℝ)+1)*t + m) * Fintype.card V + 2 * (Fintype.card V:ℝ)^2 := by
  exact_mod_cast pairs_one_shore left right (fun _ _ => True) k

/-- In the square-root estimate only the two residual private-set bounds
are multiplied. Their individual costs in the other two terms are linear. -/
theorem rectangle (size : 0 < Fintype.card V) (cover : Available G X Y)
    (lp : Fits G X P t) (rp : Fits G Y Q t)
    (lm : Residual G X P m) (rm : Residual G Y Q r)
    (pos : 0 < δ) (prod : (m:ℝ)*(1+r) ≤ δ^2*Fintype.card V) (k : ℕ) :
    (k:ℝ) * Avoiding.count X Y G.Adj ≤
      k * (δ * (Fintype.card V:ℝ)^2 + (2*((k:ℝ)+2)*t + m + r)*Fintype.card V) +
        4*(Fintype.card V:ℝ)^2 := by
  have l := pairs_real lp (private_sum rp rm) k
  have s := pairs_real rp (private_sum lp lm) k
  simp only [Nat.cast_add] at l s
  have p := split_rectangle P Q cover
  have h := mul_le_mul_of_nonneg_left p (Nat.cast_nonneg k : (0:ℝ) ≤ k)
  have j := mul_le_mul_of_nonneg_left (remainder_bound lm rm pos size prod)
    (Nat.cast_nonneg k : (0:ℝ) ≤ k)
  linarith only [l,s,h,j]

end Erdos917.ColumnElim
