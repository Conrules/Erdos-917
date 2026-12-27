import Erdos917.FlowSet
import Erdos917.LinkedTransfer

/-!
# Integer forms for the truncated demand from the third shore
-/

namespace Erdos917.Slots.Expanded
noncomputable section

def capLine (i j k h : ℕ) : Lin :=
  (500*(1+h)) • (single j+sizeAt 2) -
    (k*h) • (758 • X 0-1000 • (2 • costAt i+costAt j-X 1))

def cappedRow (i j k h : ℕ) : Wide :=
  widen (capLine i j k h*capLine i j k h) +
    (4000000*h) • ((2*k) • widen (excess i)+
      widen (single j*(costAt i-combinedSize i j)) - flowForm i j 1 + widen (missing 2))

def cappedRows (i j : ℕ) (ks : List (ℕ × ℕ)) : List Wide :=
  ks.flatMap fun (k,h) => twoBills (cappedRow i j k h) (4000000*h*(2*k+1))

def capped (p : LinkedPrices) (ks : List (ℕ × ℕ)) : Rows where
  lines := (linked p).lines
  bounds := (linked p).bounds ++ cappedRows 0 1 ks ++ cappedRows 1 0 ks

end
end Erdos917.Slots.Expanded

namespace Erdos917.Accounts
open Slots Slots.Expanded

variable {t : Data} {x y z : Loss} {w L R : ℝ}

set_option maxHeartbeats 1500000 in
theorem ExtraView.capped_row {i j : ℕ} {s d : Side} {l : Loss} {p r f g H M P : ℝ}
    (a : ExtraView (t.expanded x y z) t i s l p r) (b : View t j d f g)
    (old : Reserved t x y z w) (cross : M+P = t.da+t.bd)
    (bound : LocalFlow t.n t.a.c s.c d.c t.d.c s.y d.y t.d.y
      (d.o-t.z) s.D t.d.D H z.J M P)
    (pay : H ≤ t.left-w) (k h : ℕ) :
    0 ≤ (cappedRow i j k h).eval (t.expanded x y z) +
      (↑(4000000*h*(2*k+1) : ℕ) : ℝ)*(t.left-w) := by
  have cap := bound.mono pay k h (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  rw [sub_sub _ M P,cross] at cap
  simp only [cappedRow,flowForm,capLine,combinedSize,Form.eval_sub,Form.eval_add,
    Form.eval_scale,eval_widen,t.low,eval_product,a.extra,a.cost,a.size,b.sing,b.cost,b.size,
    t.X3,t.X0,t.X1,old.second.out,old.third.out,old.third.size,old.third.extra,old.viewD.J]
  push_cast
  linarith only [cap]

theorem ExtraView.capped_rows {i j : ℕ} {s d : Side} {l : Loss} {p r f g H M P : ℝ}
    (a : ExtraView (t.expanded x y z) t i s l p r) (b : View t j d f g)
    (old : Reserved t x y z w) (cross : M+P = t.da+t.bd)
    (bound : LocalFlow t.n t.a.c s.c d.c t.d.c s.y d.y t.d.y
      (d.o-t.z) s.D t.d.D H z.J M P)
    (pay : H ≤ t.left-w) (ks : List (ℕ × ℕ)) :
    ∀ e ∈ cappedRows i j ks, 0 ≤ e.eval (t.expanded x y z) := by
  intro e he
  obtain ⟨⟨k,h⟩,_,mem⟩ := List.mem_flatMap.mp he
  exact old.both_bills _ _ (a.capped_row b old cross bound pay k h) e mem

theorem Linked.capped_valid (c : Linked t x y z w L R) (h : FlowSet t z L R)
    (p : LinkedPrices) (small : ∀ k ∈ p.links, k ≤ 64) (ks : List (ℕ × ℕ)) :
    (capped p ks).Valid (t.expanded x y z) := by
  have old := c.base.old
  have original := c.valid p small
  have left := c.base.split.combined
  have ll : L ≤ t.left-w := (le_add_of_nonneg_right c.base.split.nonRight).trans left
  have rr : R ≤ t.left-w := (le_add_of_nonneg_left c.base.split.nonLeft).trans left
  refine ⟨original.1,?_⟩
  simp only [capped,List.forall_mem_append]
  exact ⟨⟨original.2,old.viewA.capped_rows old.second old rfl h.left ll ks⟩,
    old.viewB.capped_rows old.first old (add_comm _ _) h.right rr ks⟩

end Erdos917.Accounts