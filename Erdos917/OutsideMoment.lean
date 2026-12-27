import Erdos917.OutsidePaths
import Erdos917.OutsideAnchor

/-!
# Finding a dense rectangle from a large crossing count
-/

namespace Erdos917.Avoiding
open Finset SimpleGraph EdgeRows Rooted
open scoped Classical

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {X Y B : Finset V} {m : ℕ}
  {v : V} {δ p : ℝ}

theorem moment {D : Type*} (U : Finset D) (f : D → ℝ)
    {r n : ℝ} (pos : 0 ≤ r) (sz : (U.card:ℝ) ≤ n) (low : r*n ≤ ∑ x ∈ U, f x) :
    r*(∑ x ∈ U, f x) ≤ ∑ x ∈ U, f x ^ 2 := by
  have one (x : D) (_ : x ∈ U) : 2*r*f x ≤ f x^2+r^2 := by
    linarith only [sq_nonneg (f x-r)]
  have all := sum_le_sum one
  rw [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul] at all
  linarith only [all,mul_le_mul_of_nonneg_left (le_trans
    (mul_le_mul_of_nonneg_left sz pos) low) pos]

theorem walks_lower (pos : 0 < p)
    (many : p*(Fintype.card V:ℝ)^2 ≤ count X Y G.Adj) :
    count X Y G.Adj * (p^3*(Fintype.card V:ℝ)^2) ≤ walks G X Y := by
  let n := (Fintype.card V : ℝ)
  let E := count X Y G.Adj
  have eq : E = ∑ y ∈ Y, deg G X y := (count_symm _ _ _).trans (count_degree _ _ _)
  have h : p*n*n ≤ E := by
    unfold n E
    linarith only [many]
  have first : p*n*E ≤ ∑ y ∈ Y, deg G X y^2 := by
    rw [eq] at h ⊢
    exact moment Y (deg G X) (by positivity) (Nat.cast_le.mpr (card_le_univ _)) h
  let f (z : V × V) := common G Y z.1 z.2
  have t : p*n*E ≤ ∑ z ∈ X ×ˢ X, f z := by
    unfold f
    rw [sum_product,common_total]
    exact first
  have sz : ((X ×ˢ X).card:ℝ) ≤ n^2 := by
    rw [card_product,Nat.cast_mul,← sq]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (card_le_univ _)) 2
  have a : p^2*n*n^2 ≤ ∑ z ∈ X ×ˢ X, f z := by
    apply le_trans _ t
    linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ p*n by positivity)]
  have u := moment (X ×ˢ X) f (show 0 ≤ p^2*n by positivity) sz a
  rw [sum_product (f:=fun z => f z ^ 2)] at u
  change _ ≤ walks G X Y at u
  change E*(p^3*n^2) ≤ _
  linarith only [u,mul_le_mul_of_nonneg_left t (show 0 ≤ p^2*n by positivity)]

end Erdos917.Avoiding
