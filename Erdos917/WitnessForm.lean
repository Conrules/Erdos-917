import Erdos917.CentralBounds
import Erdos917.WitnessSet

/-!
# Encoding either witness inequality as an integer quadratic form
-/

namespace Erdos917.Slots.Expanded
noncomputable section

def witnessForm (r h d : Lin) (U : Wide) (off p : ℕ) : Wide :=
  let a := r-1000 • d+off • X 0
  let b := p • X 0-4 • r-1000 • h
  4 • (4000000 • U+3 • widen (a*a)-4000 • widen (r*h)) + widen (b*b)

def witnessRows (r h d : Lin) (U : Wide) (ks : List (ℕ × ℕ)) : List Wide :=
  ks.flatMap fun (off,p) => twoBills (witnessForm r h d U off p) 16000000

end
end Erdos917.Slots.Expanded

namespace Erdos917.Accounts
open SimpleGraph Slots Slots.Expanded
open scoped Classical

variable {τ : ℕ} {t : Data} {x y z : Loss} {w L R : ℝ}

theorem WitnessCharge.scaled {r h d U H K M n : ℝ} (c : WitnessCharge r h d (U+H))
    (le : H ≤ K) (hn : 0 ≤ n) (off p : ℕ) (eq : M = 1000*r) :
    0 ≤ 4*(4000000*U+3*(M-1000*d+off*n)^2-4000*M*h)+(p*n-4*M-1000*h)^2+
      16000000*K := by
  have bd := c 4 (p*n/1000) (d-off*n/1000) (by norm_num) (by positivity)
    (sub_le_self _ (by positivity))
  rw [eq]
  linarith only [bd,le]

set_option maxHeartbeats 900000 in
theorem CentralBudget.witness_rows (b : CentralBudget t x y z w)
    (r h d : Lin) (U : Wide) {price H : ℝ}
    (eq : r.eval t.values = 1000*price)
    (c : WitnessCharge price (h.eval t.values) (d.eval t.values)
      (U.eval (t.expanded x y z)+H))
    (le : H ≤ t.left-w) (ks : List (ℕ × ℕ)) :
    ∀ e ∈ witnessRows r h d U ks, 0 ≤ e.eval (t.expanded x y z) := by
  intro e he
  obtain ⟨⟨off,p⟩,_,mem⟩ := List.mem_flatMap.mp he
  refine b.both_bills _ _ ?_ e mem
  have bd := c.scaled le (b.u0.trans b.un) off p eq
  simp only [witnessForm,Form.eval_scale,Form.eval_add,Form.eval_sub,eval_widen,
    t.low,eval_product,t.X0]
  push_cast
  linarith only [bd]

end Erdos917.Accounts
