import Erdos917.FloorRates
import Erdos917.CancelProgram

/-!
# Pricing a private matching in the minimum-triangle program

The same lower bound on each vertex is used in both the price of
a private edge and the baseline subtracted at the exterior endpoint.
The two copies cancel in the resulting polynomial.
-/

namespace Erdos917.Slots.Selected
noncomputable section

def payment (i l : ℕ) : Quad :=
  let r := sizeAt i - inactive i
  let f := r - coverAt i
  20 • surplus i l - 4 • (f * (X 0 + 5 • (r - costAt i))) - 5 • (f * f)

def supply (k : ℕ) : Quad :=
  room k - 1000 • (X 4 * (X 0 - 2 • weight - (coverAt 0 + coverAt 1 + coverAt 2) +
    X 4 - X 3))

def reach (k : ℕ) : Quad :=
  room k - 1000 • (X 4 * (2 • X 4 + (inactive 0 + inactive 1 + inactive 2) - X 3))

def charges (k i l : ℕ) : List Quad :=
  let t := 50 • payment i l
  [t+supply k,t+reach k,t+room k]

def reserved (k : ℕ) (slopes : List ℕ) (terms : List (ℕ × ℕ)) : Rows :=
  let base := corrected k slopes terms
  let bd := base.bounds ++ charges k 0 1 ++ charges k 1 0 ++ charges k 2 0
  { base with bounds := bd }

end
end Erdos917.Slots.Selected

namespace Erdos917.Accounts
open Slots

variable {t : Data} {i l k : ℕ} {s : Side} {p q other P w : ℝ}

theorem View.payment (a : View t i s p q) (eq : (costAt l).eval t.values = other) :
    (Selected.payment i l).eval t.values = -20 * s.draw t.n t.sum other := by
  simp only [Selected.payment,Selected.surplus,Form.eval_sub,Form.eval_add,Form.eval_scale,
    eval_product,a.extra,a.cost,a.size,a.cover,a.off,t.X0,t.total,eq,Side.draw,Side.targets]
  push_cast
  ring

theorem Chosen.supply (base : Chosen t P) (eq : P = t.sum-(k : ℝ)/1000*t.n) :
    (Selected.supply k).eval t.values = 1000*(t.spare P-t.provision) := by
  simp only [Selected.supply,base.room eq,Form.eval_sub,Form.eval_add,Form.eval_scale,
    eval_product,t.X0,t.X3,t.X4,t.weight,base.first.cover,base.second.cover,base.third.cover,
    Data.provision]
  push_cast
  ring

theorem Chosen.reach (base : Chosen t P) (eq : P = t.sum-(k : ℝ)/1000*t.n) :
    (Selected.reach k).eval t.values = 1000*(t.spare P-t.unseen) := by
  simp only [Selected.reach,base.room eq,Form.eval_sub,Form.eval_add,Form.eval_scale,
    eval_product,t.X3,t.X4,base.first.off,base.second.off,base.third.off,Data.unseen]
  push_cast
  ring

theorem View.charges (a : View t i s p q) (rate : FloorRates t P w) (base : Chosen t P)
    (eq : P = t.sum-(k : ℝ)/1000*t.n) (adj : (costAt l).eval t.values = other)
    (pay : s.draw t.n t.sum other ≤ w) :
    ∀ b ∈ Selected.charges k i l, 0 ≤ b.eval t.values := by
  simp only [Selected.charges,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,
    and_true,Form.eval_add,Form.eval_scale,a.payment adj,base.supply eq,base.reach eq,base.room eq]
  push_cast
  exact ⟨by linarith only [pay,rate.service],by linarith only [pay,rate.inactive],
    by linarith only [pay,rate.base]⟩

theorem FloorCharges.rows (h : FloorCharges t w) (rate : FloorRates t P w)
    (base : Chosen t P) (cancel : CancelSet t)
    (eq : P = t.sum-(k : ℝ)/1000*t.n) (slopes : List ℕ) (terms : List (ℕ × ℕ)) :
    (Selected.reserved k slopes terms).Valid t.values := by
  obtain ⟨ln,bd⟩ := cancel.rows base eq slopes terms
  refine ⟨ln,?_⟩
  simp only [Selected.reserved,List.forall_mem_append]
  exact ⟨⟨⟨bd,base.first.charges rate base eq base.second.cost h.a⟩,
    base.second.charges rate base eq base.first.cost h.b⟩,
    base.third.charges rate base eq base.first.cost h.d⟩

end Erdos917.Accounts