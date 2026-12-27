import Erdos917.ChosenTriangle
import Erdos917.ChosenProgram
import Erdos917.Cases758Total

/-!
# A uniform gap of 0.758 for retained triangles

A triangle violating the inequality also bounds the sum on a
cheapest triangle. The replacement inequalities apply there,
even though they need not hold on the original triangle.
-/

namespace Erdos917
open SimpleGraph Accounts Slots
open scoped Classical

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {a b c : V} {r : ℝ}

theorem AnchorTriple.gap_of_certificate (t : AnchorTriple F a b c)
    (crit : EdgeCritical G 5) (scr : Screened G F)
    (low : totalCost F 4 < 0.3949*(Fintype.card V : ℝ)^2) (hp : ∀ z, r ≤ cost F 4 z)
    {k : ℕ} {slopes : List ℕ} (small : k ≤ 1000)
    (cert : Proves (Selected.initial k slopes) 3950) :
    r + (k : ℝ)/1000*(Fintype.card V+2) < cost F 4 a+cost F 4 b+cost F 4 c := by
  obtain ⟨x,y,z,p,best,xy,yz⟩ := t.cheapest
  by_contra! bad
  let P := cost F 4 x+cost F 4 y+cost F 4 z - (k : ℝ)/1000*(Fintype.card V+2)
  have price (v : V) : P ≤ cost F 4 v := by
    unfold P
    linarith only [best a b c t,bad,hp v]
  have fit : cost F 4 y+cost F 4 z ≤ (Fintype.card V : ℝ)+2 := by
    have frac : (k : ℝ)/1000 ≤ 1 := by
      have bound : (k : ℝ) ≤ 1000 := by exact_mod_cast small
      linarith only [bound]
    have hx := price x
    unfold P at hx
    linarith only [hx,mul_le_mul_of_nonneg_right frac
      (show 0 ≤ (Fintype.card V : ℝ)+2 by positivity)]
  obtain ⟨d,h,n,s,costEq⟩ := chosen_triangle p best crit scr low xy yz price fit
  have eq : P = d.sum - (k : ℝ)/1000*d.n := by rw [s,n]
  have pay : 3950*(d.n*d.n) ≤ 10000*d.C :=
    cert _ h.bounded h.payable (h.rows eq slopes)
  have pos : 0 < d.n := by rw [n]; positivity
  linarith only [sq_pos_of_pos pos,pay,costEq]

theorem AnchorTriple.cost_gap_758 (t : AnchorTriple F a b c)
    (crit : EdgeCritical G 5) (scr : Screened G F)
    (low : totalCost F 4 < 0.3949*(Fintype.card V : ℝ)^2) (hp : ∀ z, r ≤ cost F 4 z) :
    r + 0.758*(Fintype.card V+2) < cost F 4 a+cost F 4 b+cost F 4 c := by
  have use := t.gap_of_certificate crit scr low hp (k := 758)
    (slopes := [1,2,3,4,6,10,18]) (by decide) Certificate758.result
  norm_num at use
  linarith only [use]

end Erdos917
