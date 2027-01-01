import Erdos917.VariationSharp
import Erdos917.SelectorUpper

/-!
# Extracting a dense table of private witnesses from an excess of edges
-/

namespace Erdos917.Variation
open Finset SimpleGraph
open scoped Classical

noncomputable section

open Charge

open Avoiding EdgeRows Rooted TraceFit

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {X Y B : Finset V}
  {P Q : V → V → Prop} {m k r s t : ℕ} {L K D δ ε : ℝ}


structure DenseTable (G : SimpleGraph V) (X Y : Finset V) (P : V → V → Prop)
    (m k : ℕ) (L : ℝ) : Prop where
  disjoint : Disjoint X Y
  covered : Crossing.Available G X Y
  left : Residual G X P m
  right : TraceBound G Y k
  dense : 2*(Fintype.card V:ℝ)^2 ≤ L*Draw.length (Draw.eligible G X Y P)

theorem table_of_corner (bad : ¬ Crossing.Small G G X Y t δ)
    (x : Budget G X t m k) (y : Budget G Y t m k)
    (hL : 1 ≤ L) (wide : 4 ≤ L*δ)
    (few : 2*(t:ℝ) ≤ δ*Fintype.card V) :
    ∃ U W P, DenseTable G U W P m k L := by
  obtain ⟨A,P,hA,l,a,c⟩ := x
  obtain ⟨B,Q,hB,u,b,d⟩ := y
  obtain ⟨U,hU,W,hW,dis,cover,big⟩ := Crossing.find_rectangle bad hA hB
  have bound : ((pairs G U W P Q).card : ℝ) ≤ ((t:ℝ)+t)*Fintype.card V := by
    exact_mod_cast pairs_bound (l.mono hU) (u.mono hW)
  have lp : 0 < L := by linarith
  by_cases fit : 2*(Fintype.card V:ℝ)^2 ≤ L*Draw.length (Draw.eligible G U W P)
  · exact ⟨U,W,P,dis,cover,a.mono hU,d.mono hW,fit⟩
  refine ⟨W,U,Q,dis.symm,cover.flip,b.mono hW,c.mono hU,?_⟩
  rw [Draw.residual_length] at fit ⊢
  push Not at fit
  linarith only [fit,mul_le_mul_of_nonneg_left bound lp.le,
    mul_le_mul_of_nonneg_left (split_cost G U W P Q cover) lp.le,
    mul_lt_mul_of_pos_left big lp,
    mul_le_mul_of_nonneg_right wide (sq_nonneg (Fintype.card V:ℝ)),
    mul_le_mul_of_nonneg_right few (by positivity : 0 ≤ L*Fintype.card V)]

theorem dense_table [DecidableRel G.Adj] (crit : EdgeCritical G 5)
    (low : MatchingBound (without G B) m) (high : MatchingBound G k)
    (he : 0 < ε) (eq : δ = (ε/18)^3/6)
    (size : 1 < δ*Fintype.card V) (budget : 2*(B.card:ℝ) ≤ δ*Fintype.card V)
    (hL : 1 ≤ L) (wide : 4 ≤ L*δ)
    (dense : (1/4+ε)*(Fintype.card V:ℝ)^2 ≤ (G.edgeFinset.card:ℝ)) :
    ∃ U W P, DenseTable G U W P (30*m) (30*k) L := by
  have np : 0 < (Fintype.card V:ℝ) := by
    by_contra! nonpos
    rw [le_antisymm nonpos (Nat.cast_nonneg _)] at size
    linarith only [size]
  have count : (B.card:ℝ) ≤ δ*Fintype.card V := by
    linarith only [budget,Nat.cast_nonneg (α:=ℝ) B.card]
  have h := Crossing.surviving_many crit le_rfl he eq size count dense
  have pos := (show 0 < ε*(Fintype.card V:ℝ)^3 by positivity).trans_le h
  obtain ⟨v,a,b,_,_,_,bad⟩ := Crossing.resistant_triangle pos
  exact table_of_corner bad.1 (Draw.match_budget crit low high _)
    (Draw.match_budget crit low high _) hL wide budget

end

end Erdos917.Variation
