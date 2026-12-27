import Erdos917.WitnessForm

/-!
# Both sets of witness bounds for one order of the first two anchors
-/

namespace Erdos917.Slots.Expanded
noncomputable section

def witnessRate (τ i j : ℕ) : Lin :=
  τ • X 0 - 1000 • (2 • costAt i + costAt j - X 1)

def pairWitness (τ i j : ℕ) (ks : List (ℕ × ℕ)) : List Wide :=
  witnessRows (witnessRate τ i j) (sizeAt i-inactive i-coverAt i-overlapAt 2)
    (2 • sizeAt i+single j+sizeAt 2-2 • costAt i-3 • coverAt i)
    (remainder i j+3 • widen (excess 2)) ks

def thirdWitness (τ i j : ℕ) (ks : List (ℕ × ℕ)) : List Wide :=
  witnessRows (witnessRate τ i j) (sizeAt 2-inactive 2-coverAt 2-overlapAt i)
    (coverAt 2+overlapAt i-overlapAt 2) (widen (excess i)) ks

end
end Erdos917.Slots.Expanded

namespace Erdos917.Accounts
open SimpleGraph Slots Slots.Expanded
open scoped Classical

variable {τ : ℕ} {t : Data} {x y z : Loss} {w L R : ℝ}

theorem ExtraView.witness_forms {i j : ℕ} {s d : Side} {l : Loss} {p r f g H : ℝ}
    (a : ExtraView (t.expanded x y z) t i s l p r) (b : View t j d f g)
    (old : CentralBudget t x y z w)
    (c : WitnessSide τ s d t.d t.n t.sum t.z t.a.c H)
    (pay : H ≤ t.left-w) (ks ps : List (ℕ × ℕ)) :
    (∀ e ∈ pairWitness τ i j ks, 0 ≤ e.eval (t.expanded x y z)) ∧
    (∀ e ∈ thirdWitness τ i j ps, 0 ≤ e.eval (t.expanded x y z)) := by
  have eq : (witnessRate τ i j).eval t.values =
      1000*(t.a.c+(τ : ℝ)/1000*t.n-2*s.c-d.c) := by
    simp only [witnessRate,Form.eval_sub,Form.eval_add,Form.eval_scale,a.cost,b.cost,t.X0,t.X1]
    push_cast
    ring
  constructor
  · unfold pairWitness
    refine old.witness_rows _ _ _ _ eq ?_ pay ks
    simp only [Form.eval_add,Form.eval_sub,Form.eval_scale,a.size,a.off,a.cover,old.third.over,
      b.sing,old.third.size,a.cost,a.remainder_eq b,eval_widen,t.low,old.third.extra]
    push_cast
    rw [add_right_comm _ _ H]
    exact c.pair
  unfold thirdWitness
  refine old.witness_rows _ _ _ _ eq ?_ pay ps
  simp only [Form.eval_add,Form.eval_sub,old.third.size,old.third.off,old.third.cover,a.over,
    old.third.over,eval_widen,t.low,a.extra]
  exact c.third

end Erdos917.Accounts
