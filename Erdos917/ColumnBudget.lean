import Erdos917.ColumnJoin

/-!
# A product of residual bounds after deleting vertices and fitting incidences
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

/-- Discard at most t vertices, spend rank at most t per copy, and
measure private selections only on the remaining incidences. -/
def Reduced (G : SimpleGraph V) (X : Finset V) (t m : ℕ) : Prop :=
  ∃ A P, Rooted.Trimmed X A t ∧ Fits G A P t ∧ Residual G A P m

omit [Fintype V] in
theorem Reduced.mono (h : Reduced G X t m) (s : Y ⊆ X) : Reduced G Y t m := by
  obtain ⟨A,P,⟨_,size⟩,fit,left⟩ := h
  refine ⟨Y ∩ A,P,⟨inter_subset_left,?_⟩,fit.mono inter_subset_right,left.mono inter_subset_right⟩
  refine (card_le_card ?_).trans size
  intro x hx
  obtain ⟨hy, no⟩ := mem_sdiff.mp hx
  exact mem_sdiff.mpr ⟨s hy,fun ha => no (mem_inter.mpr ⟨hy,ha⟩)⟩

/-- Successful if the two residual indices have small product. -/
def Joint (G : SimpleGraph V) (X Y : Finset V) (t : ℕ) (w : ℝ) : Prop :=
  ∃ m r, Reduced G X t m ∧ Reduced G Y t r ∧ ((m:ℝ)+1)*(r+1) ≤ w

omit [Fintype V] in
theorem Joint.flip (h : Joint G X Y t δ) : Joint G Y X t δ := by
  obtain ⟨m,r,l,u,h⟩ := h
  exact ⟨r,m,u,l,by rwa [mul_comm]⟩

theorem small_rectangle (le : F ≤ G) (size : 0 < Fintype.card V)
    (h : Joint G X Y t ε) (pos : 0 < δ)
    (kp : 0 < k) (big : 8 ≤ (k:ℝ)*δ)
    (sq : ε ≤ δ^2*Fintype.card V)
    (add : 2*((k:ℝ)+2)*t + ε ≤ δ/2*Fintype.card V) :
    Small G F X Y t δ := by
  obtain ⟨m,r,⟨A,P,ta,lp,lm⟩,⟨B,Q,tb,rp,rm⟩,prod⟩ := h
  refine ⟨A,B,ta,tb,?_⟩
  intro U hu W hw _ av
  have one : (m:ℝ)*(1+r) ≤ δ^2*Fintype.card V := by
    linarith only [sq,prod,Nat.cast_nonneg (α := ℝ) r]
  have more : 2*((k:ℝ)+2)*t + m + r ≤ δ/2*Fintype.card V := by
    linarith only [prod,add,mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (Nat.cast_nonneg r)]
  have rect := rectangle size av (lp.mono hu) (rp.mono hw) (lm.mono hu) (rm.mono hw) pos one k
  apply (count_subgraph le U W).trans
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr kp : (0:ℝ) < k)
  have a := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right more (Nat.cast_nonneg (Fintype.card V)))
    (Nat.cast_nonneg (α := ℝ) k)
  have b := mul_le_mul_of_nonneg_right big (sq_nonneg (Fintype.card V:ℝ))
  linarith only [rect,a,b]

theorem sparse [DecidableRel F.Adj] (crit : EdgeCritical G 5) (le : F ≤ G)
    {w : ℝ} (he : 0 < ε) (eq : δ = (ε/18)^3/6)
    (size : 1 < δ*Fintype.card V) (budget : (t:ℝ) ≤ δ*Fintype.card V)
    (kp : 0 < k) (big : 8 ≤ (k:ℝ)*δ)
    (sq : w ≤ δ^2*Fintype.card V)
    (add : 2*((k:ℝ)+2)*t + w ≤ δ/2*Fintype.card V)
    (localTest : ∀ v a b, F.Adj v a → F.Adj a b → F.Adj b v →
      Joint G (link F v b) (link F v a) t w ∨
      Joint G (link F a v) (link F a b) t w ∨
      Joint G (link F b a) (link F b v) t w) :
    (F.edgeFinset.card:ℝ) < (1/4+ε)*(Fintype.card V:ℝ)^2 := by
  by_contra! dense
  have pos : 0 < δ := by rw [eq]; positivity
  have npos : 0 < (Fintype.card V : ℝ) := by
    by_contra! no
    rw [le_antisymm no (Nat.cast_nonneg _)] at size
    linarith only [size]
  have hot := (show 0 < ε*(Fintype.card V:ℝ)^3 by positivity).trans_le
    (surviving_many crit le he eq size budget dense)
  obtain ⟨v,a,b,va,ab,bv,h1,h2,h3⟩ := resistant_triangle hot
  rcases localTest v a b va ab bv with h | h | h
  · exact h1 (small_rectangle le (Nat.cast_pos.mp npos) h pos kp big sq add)
  · exact h2 (small_rectangle le (Nat.cast_pos.mp npos) h pos kp big sq add)
  · exact h3 (small_rectangle le (Nat.cast_pos.mp npos) h pos kp big sq add)

end Erdos917.ColumnElim
