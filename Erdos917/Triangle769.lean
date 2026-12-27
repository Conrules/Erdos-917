import Erdos917.Cases769Total

/-!
# A uniform gap of 0.769 for retained triangles

A triangle violating the inequality also bounds the sum on a
cheapest triangle. The replacement inequalities apply there,
even though they need not hold on the original triangle.
-/

namespace Erdos917
open SimpleGraph Accounts Slots
open scoped Classical

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {a b c : V} {r : ℝ}

theorem AnchorTriple.gap_of_reserved_certificate (t : AnchorTriple F a b c)
    (crit : EdgeCritical G 5) (scr : Screened G F)
    (low : totalCost F 4 < 0.3949*(Fintype.card V : ℝ)^2) (hp : ∀ z, r ≤ cost F 4 z)
    {k : ℕ} {slopes : List ℕ} {terms : List (ℕ × ℕ)} (small : k ≤ 800)
    (cert : Proves (Selected.reserved k slopes terms) 3950) :
    r + (k : ℝ)/1000*(Fintype.card V+2) < cost F 4 a+cost F 4 b+cost F 4 c := by
  obtain ⟨x,y,z,p,best,xy,yz⟩ := t.cheapest
  by_contra! bad
  let P := cost F 4 x+cost F 4 y+cost F 4 z - (k : ℝ)/1000*(Fintype.card V+2)
  have price (v : V) : P ≤ cost F 4 v := by
    unfold P
    linarith only [best a b c t,bad,hp v]
  have near : cost F 4 y+cost F 4 z ≤ 0.8*((Fintype.card V : ℝ)+2) := by
    have frac : (k : ℝ)/1000 ≤ 0.8 := by
      have bound : (k : ℝ) ≤ 800 := by exact_mod_cast small
      linarith only [bound]
    have hx := price x
    unfold P at hx
    linarith only [hx,mul_le_mul_of_nonneg_right frac
      (show 0 ≤ (Fintype.card V : ℝ)+2 by positivity)]
  have ha : 2*cost F 4 x ≤ 0.8*((Fintype.card V : ℝ)+2) := by
    linarith only [near,xy,yz]
  have fit : cost F 4 y+cost F 4 z ≤ (Fintype.card V : ℝ)+2 := by
    linarith only [near,Nat.cast_nonneg (α := ℝ) (Fintype.card V)]
  obtain ⟨d,h,matchData,n,s,costEq⟩ := matched_triangle p best crit scr low xy yz price fit
  have draw := matchData.draw p best crit scr low price ha
  have rates := matchData.rates (P := P) p best crit scr costEq
  have cancel := matchData.cancel p best crit scr
  have eq : P = d.sum - (k : ℝ)/1000*d.n := by rw [s,n]
  have pay : 3950*(d.n*d.n) ≤ 10000*d.C :=
    cert _ h.bounded h.payable (draw.rows rates h cancel eq slopes terms)
  have pos : 0 < d.n := by rw [n]; positivity
  linarith only [sq_pos_of_pos pos,pay,costEq]

theorem AnchorTriple.cost_gap_769 (t : AnchorTriple F a b c)
    (crit : EdgeCritical G 5) (scr : Screened G F)
    (low : totalCost F 4 < 0.3949*(Fintype.card V : ℝ)^2) (hp : ∀ z, r ≤ cost F 4 z) :
    r + 0.769*(Fintype.card V+2) < cost F 4 a+cost F 4 b+cost F 4 c := by
  have use := t.gap_of_reserved_certificate crit scr low hp (k := 769)
    (slopes := [1,2,3,4,6,10,18]) (terms := [(1,2),(1,6),(2,2),(2,6),(3,2),(3,6),(4,2),(4,6),(6,2),(6,6),(10,2),(10,6),(16,2),(16,6)])
    (by decide) Certificate769.result
  norm_num at use
  linarith only [use]

end Erdos917
