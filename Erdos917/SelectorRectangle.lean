import Erdos917.SelectorLog
import Erdos917.SelectorPairs

/-!
# The logarithmic private selection test for bridge rectangles
-/

namespace Erdos917.Selector
open Finset SimpleGraph
open scoped Classical

noncomputable section

open Avoiding EdgeRows Rooted TraceFit

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {X Y B : Finset V}
  {P Q : V → V → Prop} {m k r s t : ℕ} {L K D δ ε : ℝ}

/-- K bounds the number of conflicts for each pair of distinct rows. -/
structure Pass (n L m K : ℝ) : Prop where
  one : 1 ≤ K
  scale : n ≤ K^2
  log : coefficient L*(1+40960*L^2*m*K/n)^4 ≤ Real.log (n/K)

theorem residual (a : Residual G X P m) (b : TraceBound G Y k)
    (hL : 1 ≤ L) (n : 0 < Fintype.card V) (width : (k:ℝ) ≤ K)
    (pass : Pass (Fintype.card V) L m K) :
    L*Avoiding.count X Y (Remaining G X Y P) < 2*(Fintype.card V:ℝ)^2 := by
  rw [← Draw.residual_length]
  exact obstruction hL pass.one (Nat.cast_nonneg _) n pass.scale
    (clashes_sym G Y) (fun x => by simp [Draw.clashes])
    (fun x z => (Draw.clash_limit b x z).trans width) (all_samples a Y) pass.log

theorem rectangle (n : 0 < Fintype.card V) (hL : 1 ≤ L)
    (l : Fits G X P t) (u : Fits G Y Q t)
    (a : Residual G X P m) (b : Residual G Y Q r)
    (c : TraceBound G X k) (d : TraceBound G Y s)
    (left : (s:ℝ) ≤ K) (right : (k:ℝ) ≤ D)
    (fit : Pass (Fintype.card V) L m K) (other : Pass (Fintype.card V) L r D)
    (cover : Crossing.Available G X Y) :
    L*Avoiding.count X Y G.Adj <
      4*(Fintype.card V:ℝ)^2 + 2*L*t*(Fintype.card V:ℝ) := by
  have bound : ((pairs G X Y P Q).card : ℝ) ≤ ((t:ℝ)+t)*Fintype.card V := by
    exact_mod_cast pairs_bound l u
  have lp : 0 ≤ L := by linarith
  linarith only [mul_le_mul_of_nonneg_left bound lp,
    mul_le_mul_of_nonneg_left (split_cost G X Y P Q cover) lp,residual a d hL n left fit,
    residual b c hL n right other]

theorem small (n : 0 < Fintype.card V) (hL : 1 ≤ L) (wide : 4 ≤ L*δ)
    (few : 2*(t:ℝ) ≤ δ*Fintype.card V)
    (x : Budget G X t m k) (y : Budget G Y t r s)
    (left : (s:ℝ) ≤ K) (right : (k:ℝ) ≤ D)
    (fit : Pass (Fintype.card V) L m K) (other : Pass (Fintype.card V) L r D) :
    Crossing.Small G G X Y t δ := by
  obtain ⟨A,P,hA,l,a,c⟩ := x
  obtain ⟨B,Q,hB,u,b,d⟩ := y
  refine ⟨A,B,hA,hB,?_⟩
  intro U hU W hW _ cover
  have bound := rectangle n hL (l.mono hU) (u.mono hW) (a.mono hU) (b.mono hW)
    (c.mono hU) (d.mono hW) left right fit other cover
  have lp : 0 < L := by linarith
  apply le_of_mul_le_mul_left _ lp
  linarith only [bound,mul_le_mul_of_nonneg_right wide (sq_nonneg (Fintype.card V:ℝ)),
    mul_le_mul_of_nonneg_right few (by positivity : 0 ≤ L*Fintype.card V)]

end

end Erdos917.Selector
