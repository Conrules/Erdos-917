import Erdos917.ColumnVariation

/-!
# A logarithmic test after removing the fitted incidences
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

variable {L K : ℝ}

theorem varying_rectangle (size : 0 < Fintype.card V) (cover : Available G X Y)
    (lp : Fits G X P t) (rp : Fits G Y Q t)
    (lm : Residual G X P m) (rm : Residual G Y Q r)
    (hL : 1 ≤ L) (wide : 2 ≤ L*δ) (width : (r:ℝ) ≤ K)
    (pass : Variation.Pass (Fintype.card V) L m K) (k : ℕ) :
    (k:ℝ) * Avoiding.count X Y G.Adj ≤
      k * (δ * (Fintype.card V:ℝ)^2 + (2*((k:ℝ)+2)*t + m + r)*Fintype.card V) +
        4*(Fintype.card V:ℝ)^2 := by
  have l := pairs_real lp (private_sum rp rm) k
  have s := pairs_real rp (private_sum lp lm) k
  simp only [Nat.cast_add] at l s
  have p := split_rectangle P Q cover
  have h := mul_le_mul_of_nonneg_left p (Nat.cast_nonneg k : (0:ℝ) ≤ k)
  have cells := variation_bound lm rm hL size width pass
  have raw : Avoiding.count X Y (Bare G X Y P Q) ≤ δ*(Fintype.card V:ℝ)^2 := by
    apply le_of_mul_le_mul_left _ (zero_lt_one.trans_le hL)
    linarith only [cells,mul_le_mul_of_nonneg_right wide (sq_nonneg (Fintype.card V:ℝ))]
  have j := mul_le_mul_of_nonneg_left raw
    (Nat.cast_nonneg k : (0:ℝ) ≤ k)
  linarith only [l,s,h,j]

/-- Both sides use a residual bound. The width K is independent of
the private-set bound of the original graph. -/
theorem varying_small (le : F ≤ G) (size : 0 < Fintype.card V)
    (l : Reduced G X t m) (u : Reduced G Y t r) (kp : 0 < k)
    (big : 8 ≤ (k:ℝ)*δ) (hL : 1 ≤ L) (wide : 2 ≤ L*δ) (width : (r:ℝ) ≤ K)
    (pass : Variation.Pass (Fintype.card V) L m K)
    (add : 2*((k:ℝ)+2)*t + m + r ≤ δ/2*Fintype.card V) :
    Small G F X Y t δ := by
  obtain ⟨A,P,ta,lp,lm⟩ := l
  obtain ⟨B,Q,tb,rp,rm⟩ := u
  refine ⟨A,B,ta,tb,?_⟩
  intro U hu W hw _ av
  have rect := varying_rectangle size av (lp.mono hu) (rp.mono hw) (lm.mono hu) (rm.mono hw)
    hL wide width pass k
  apply (count_subgraph le U W).trans
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr kp : (0:ℝ) < k)
  have a := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right add (Nat.cast_nonneg (Fintype.card V)))
    (Nat.cast_nonneg (α := ℝ) k)
  have b := mul_le_mul_of_nonneg_right big (sq_nonneg (Fintype.card V:ℝ))
  linarith only [rect,a,b]

theorem varying_upper [DecidableRel G.Adj] (crit : EdgeCritical G 5)
    (h : Reduced G univ t m) (he : 0 < ε) (eq : δ = (ε/18)^3/6)
    (size : 1 < δ*Fintype.card V) (budget : (t:ℝ) ≤ δ*Fintype.card V)
    (kp : 0 < k) (big : 8 ≤ (k:ℝ)*δ) (hL : 1 ≤ L) (wide : 2 ≤ L*δ)
    (width : (m:ℝ) ≤ K) (pass : Variation.Pass (Fintype.card V) L m K)
    (add : 2*((k:ℝ)+2)*t + m + m ≤ δ/2*Fintype.card V) :
    (G.edgeFinset.card:ℝ) < (1/4+ε)*(Fintype.card V:ℝ)^2 := by
  by_contra! dense
  have np : 0 < (Fintype.card V:ℝ) := by
    by_contra! nonpos
    rw [le_antisymm nonpos (Nat.cast_nonneg _)] at size
    linarith only [size]
  have count := Crossing.surviving_many crit le_rfl he eq size budget dense
  have pos := (show 0 < ε*(Fintype.card V:ℝ)^3 by positivity).trans_le count
  obtain ⟨v,a,b,_,_,_,bad⟩ := Crossing.resistant_triangle pos
  exact bad.1 (varying_small le_rfl (Nat.cast_pos.mp np)
    (h.mono (subset_univ _)) (h.mono (subset_univ _)) kp big hL wide width pass add)

end Erdos917.ColumnElim
