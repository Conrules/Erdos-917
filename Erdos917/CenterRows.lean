import Erdos917.CenterData

/-!
# Quadratic rows for the three single-anchor classes

One may omit a class, charge its two remaining shores with slope
one half, or use slope one. Every choice has the same coefficient
on the cost of the single-anchor class.
-/

namespace Erdos917.Slots.Selected
noncomputable section

def centerLine (i j l t : ℕ) : Lin :=
  X 0-costAt i-X 4-2 • coverAt j-2 • coverAt l-costAt t

def centerUnit (k i j l t b c w : ℕ) : Quad :=
  let A := centerLine i j l t
  let E := surplus j b+surplus l c
  let s := single i
  let target : Quad := 80 • (s*(1000 • costAt t-price k))
  if w = 0 then 0
  else if w = 1 then 10000 • ((2 • s-A)*(2 • s-A))+40000 • E-target
  else 20000 • ((s-A)*(s-A))+80000 • E-target

def centerRows (k : ℕ) (w : ℕ × ℕ × ℕ) : List Quad :=
  let r := centerUnit k 0 1 2 1 0 0 w.1+centerUnit k 1 2 0 0 0 1 w.2.1+
    centerUnit k 2 0 1 0 1 0 w.2.2
  [r+80 • room k,r+80 • reach k,r+80 • supply k]

def centerSystem (k : ℕ) (slopes : List ℕ) (terms : List (ℕ × ℕ))
    (choices : List (ℕ × ℕ × ℕ)) : Rows :=
  let base := corrected k slopes terms
  {base with bounds := base.bounds ++ choices.flatMap (centerRows k)}

end
end Erdos917.Slots.Selected

namespace Erdos917.Accounts
open Slots

variable {k i j l t b c : ℕ} {x : Data} {s v z : Side} {p q d e f g H P D B C : ℝ}

theorem View.center_eval (u : View x i s p q) (y : View x j v d e) (a : View x l z f g)
    (eq : P = x.sum-(k : ℝ)/1000*x.n)
    (td : (costAt t).eval x.values = D) (bb : (costAt b).eval x.values = B)
    (cc : (costAt c).eval x.values = C)
    (h : ViewCharge s v z x.n x.sum x.z x.u P D B C H) (w : ℕ) :
    0 ≤ (Selected.centerUnit k i j l t b c w).eval x.values+80000*H := by
  unfold Selected.centerUnit
  dsimp only
  split
  · simp only [Form.eval_zero,zero_add]
    exact mul_nonneg (by norm_num) h.1
  have one := h.2 (1/2) (by norm_num) (by norm_num)
  have two := h.2 1 (by norm_num) (by norm_num)
  unfold Side.afterMatch at one two
  split <;>
    simp only [Selected.centerLine,Selected.surplus,Form.eval_scale,Form.eval_sub,
      Form.eval_add,eval_product,x.selected_price,← eq,u.sing,u.cost,y.cover,a.cover,td,
      bb,cc,x.X0,x.X4,x.total,y.extra,a.extra,y.cost,a.cost] <;> push_cast
  · linarith only [one]
  linarith only [two]

end Erdos917.Accounts