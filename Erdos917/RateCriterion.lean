import Erdos917.CenterProgram
import Erdos917.TriangleRate

/-!
# A triangle price with adjustable total cost and common-neighbor allowance
-/

namespace Erdos917
open SimpleGraph Accounts Slots

variable {V : Type*} [Fintype V] {F G : SimpleGraph V} {D σ : ℝ}
    {k τ m : ℕ} {slopes : List ℕ} {terms : List (ℕ × ℕ)}
    {choices : List (ℕ × ℕ × ℕ)}

theorem center_criterion (crit : EdgeCritical G 5) (scr : Screened G F)
    (low : totalCost F 4 < D*(Fintype.card V : ℝ)^2)
    (lo : 0.3 ≤ D) (hi : D ≤ 1) (coef : 10000*D ≤ (m : ℝ))
    (hs : 0 ≤ σ) (fit : 8*(D+0.0001) ≤ 8-(2.2-σ)^2)
    (step : (τ : ℝ)/1000+σ ≤ (k : ℝ)/1000) (small : k ≤ 800)
    (cert : Proves (Selected.centerSystem k slopes terms choices) m) :
    TriangleRate F τ := by
  intro a b c r t hp
  obtain ⟨x,y,z,p,best,xy,yz⟩ := t.cheapest
  by_contra! bad
  let P := cost F 4 x+cost F 4 y+cost F 4 z-(k : ℝ)/1000*(Fintype.card V+2)
  have pos : 0 ≤ (Fintype.card V : ℝ)+2 := by positivity
  have extra (v : V) : P+σ*(Fintype.card V+2) ≤ cost F 4 v := by
    unfold P
    linarith only [best a b c t,bad,hp v,mul_le_mul_of_nonneg_right step pos]
  have price (v : V) : P ≤ cost F 4 v :=
    (le_add_of_nonneg_right (mul_nonneg hs pos)).trans (extra v)
  have near : cost F 4 y+cost F 4 z ≤ 0.8*((Fintype.card V : ℝ)+2) := by
    have frac : (k : ℝ)/1000 ≤ 0.8 := by
      have bound : (k : ℝ) ≤ 800 := by exact_mod_cast small
      linarith only [bound]
    have hx := price x
    unfold P at hx
    linarith only [hx,mul_le_mul_of_nonneg_right frac pos]
  have ha : 2*cost F 4 x ≤ 0.8*((Fintype.card V : ℝ)+2) := by
    linarith only [near,xy,yz]
  have last : cost F 4 y+cost F 4 z ≤ (Fintype.card V : ℝ)+2 :=
    by linarith only [near,pos]
  have cap := center_limit scr low extra hs fit
  have upper := center_bound low ha lo
  have high : centerCost F x ≤ ((Fintype.card V : ℝ)+2)*(Fintype.card V+2) := by
    linarith only [upper,mul_le_mul_of_nonneg_right hi (sq_nonneg ((Fintype.card V : ℝ)+2))]
  obtain ⟨d,h,matchData,n,s,costEq⟩ := center_matched p best crit scr cap high xy yz price last
  have info := matchData.center_data p best crit scr xy yz price costEq
  have cancel := matchData.cancel p best crit scr
  have eq : P = d.sum - (k : ℝ)/1000*d.n := by rw [s,n]
  have pay : (m : ℝ)*(d.n*d.n) ≤ 10000*d.C :=
    cert _ h.bounded h.payable (info.rows h cancel eq slopes terms choices)
  have lower := (mul_le_mul_of_nonneg_right coef (mul_self_nonneg d.n)).trans pay
  rw [n,costEq] at lower
  linarith only [lower,upper]

end Erdos917