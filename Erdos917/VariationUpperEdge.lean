import Erdos917.VariationLog
import Erdos917.SelectorUpper

/-!
# Bridge rectangles and the finite six-color bound at the new scale
-/

namespace Erdos917.Variation
open Finset SimpleGraph
open scoped Classical

noncomputable section

open Charge

open Avoiding EdgeRows Rooted TraceFit

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {X Y B : Finset V}
  {P Q : V → V → Prop} {m k r s t : ℕ} {L K D δ ε : ℝ}

/-- K bounds the number of conflicts for each pair of distinct rows. -/
structure Pass (n L m K : ℝ) : Prop where
  one : 1 ≤ K
  scale : n ≤ K^2
  log : coefficient L*growth (1+35840*L^2*m*K/n) ≤ Real.log (n/K)

theorem residual_cells (a : Residual G X P m) (b : TraceBound G Y k)
    (hL : 1 ≤ L) (n : 0 < Fintype.card V) (width : (k:ℝ) ≤ K)
    (pass : Pass (Fintype.card V) L m K) :
    L*Avoiding.count X Y (Remaining G X Y P) < 2*(Fintype.card V:ℝ)^2 := by
  rw [← Draw.residual_length]
  exact obstruction hL pass.one (Nat.cast_nonneg _) n pass.scale
    (Selector.clashes_sym G Y) (fun x => by simp [Draw.clashes])
    (fun x z => (Draw.clash_limit b x z).trans width) (Selector.all_samples a Y) pass.log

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
    mul_le_mul_of_nonneg_left (split_cost G X Y P Q cover) lp,residual_cells a d hL n left fit,
    residual_cells b c hL n right other]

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

theorem upper_edge [DecidableRel G.Adj] (crit : EdgeCritical G 5)
    (low : MatchingBound (without G B) m) (high : MatchingBound G k)
    (he : 0 < ε) (eq : δ = (ε/18)^3/6)
    (size : 1 < δ*Fintype.card V) (budget : 2*(B.card:ℝ) ≤ δ*Fintype.card V)
    (hL : 1 ≤ L) (wide : 4 ≤ L*δ) (width : 30*(k:ℝ) ≤ K)
    (pass : Pass (Fintype.card V) L (30*(m:ℝ)) K) :
    (G.edgeFinset.card:ℝ) < (1/4+ε)*(Fintype.card V:ℝ)^2 := by
  by_contra! dense
  have np : 0 < (Fintype.card V:ℝ) := by
    by_contra! nonpos
    rw [le_antisymm nonpos (Nat.cast_nonneg _)] at size
    linarith only [size]
  have count : (B.card:ℝ) ≤ δ*Fintype.card V := by
    linarith only [budget,Nat.cast_nonneg (α:=ℝ) B.card]
  have h := Crossing.surviving_many crit le_rfl he eq size count dense
  have pos := (show 0 < ε*(Fintype.card V:ℝ)^3 by positivity).trans_le h
  obtain ⟨v,a,b,_,_,_,bad⟩ := Crossing.resistant_triangle pos
  have e : ((30*k:ℕ):ℝ) ≤ K := by push_cast; exact width
  have f : Pass (Fintype.card V) L (↑(30*m:ℕ)) K := by push_cast; exact pass
  exact bad.1 (small (Nat.cast_pos.mp np) hL wide budget (Draw.match_budget crit low high _)
    (Draw.match_budget crit low high _) e e f f)

end

end Erdos917.Variation
