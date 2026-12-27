import Erdos917.ReserveTriangle
import Erdos917.WideTransfer

/-!
# Rows for the five possible charges on the common neighborhood

Each row uses a single private matching. We retain all five valid
lower bounds for the cost reserved at the common neighbors.
-/

namespace Erdos917.Slots.Expanded
noncomputable section

def batchAmount (i : ℕ) : Quad :=
  let f := radius i - coverAt i
  f * (20 • X 0 + 100 • (X 1 + radius i - 2 • costAt i)) + 25 • (f*f)

def earned (i : ℕ) : Wide :=
  100 • widen (excess i) - widen (batchAmount i)

def remainingReach : Wide :=
  widen (balance-X 4 * (2 • X 4+(inactive 0+inactive 1+inactive 2)-X 3)) -
    (lost 0 + lost 1 + lost 2)

def remainingService : Wide :=
  widen (balance-X 4 * (X 0-2 • weight-(coverAt 0+coverAt 1+coverAt 2)+X 4-X 3)) -
    (service 0 + service 1 + service 2)

def remainingMark : Wide := widen (balance - X 4 * markedGap 0 2)
def remainingQuartet : Wide := widen (3 • balance-X 4 * (5 • X 0-3 • sumCosts-X 5-3 • X 3))

def batchRows (i : ℕ) : List Wide :=
  [earned i + 100 • widen balance,earned i + 100 • remainingReach,
   earned i + 100 • remainingService,earned i + 100 • remainingMark,
   3 • earned i + 100 • remainingQuartet]

def reserved (pr : Prices) : Rows where
  lines := (program pr).lines
  bounds := (program pr).bounds ++ batchRows 0 ++ batchRows 1 ++ batchRows 2

end
end Erdos917.Slots.Expanded

namespace Erdos917.Accounts
open Slots Slots.Expanded

variable {t : Data} {x y z : Loss} {w : ℝ}

theorem ExtraView.batch_amount {v : Values} {i : ℕ} {s : Side} {l : Loss} {p q : ℝ}
    (a : ExtraView v t i s l p q) :
    (batchAmount i).eval t.values = 100*s.batch t.n t.a.c := by
  simp only [batchAmount,Form.eval_add,Form.eval_sub,Form.eval_scale,eval_product,a.cover,
    a.rad,a.cost,t.X0,t.X1,Side.batch]
  push_cast
  ring

theorem Reserved.batch_rows (h : Reserved t x y z w) {i : ℕ} {s : Side} {l : Loss} {p q : ℝ}
    (a : ExtraView (t.expanded x y z) t i s l p q)
    (pay : s.batch t.n t.a.c + w ≤ t.left + s.D) :
    ∀ r ∈ batchRows i, 0 ≤ r.eval (t.expanded x y z) := by
  simp only [batchRows,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,
    and_true,earned,remainingReach,remainingService,remainingMark,remainingQuartet,markedGap,
    Form.eval_add,Form.eval_sub,Form.eval_scale,eval_widen,t.low,eval_product,a.extra,
    a.batch_amount,h.balance_eq,t.X0,t.X3,t.X4,t.X5,t.total,t.weight,h.first.cover,
    h.second.cover,h.third.cover,h.first.off,h.second.off,h.third.off,h.first.cost,h.third.cost,
    h.viewA.f,h.viewB.f,h.viewD.f,h.viewA.g,h.viewB.g,h.viewD.g]
  push_cast
  refine ⟨?_,?_,?_,?_,?_⟩
  · linarith only [h.non,pay]
  · linarith only [h.reach,pay]
  · linarith only [h.supply,pay]
  · linarith only [h.mark,pay]
  linarith only [h.quartet,pay]

theorem Reserved.valid (h : Reserved t x y z w) (pr : Prices) :
    (reserved pr).Valid (t.expanded x y z) := by
  have old := h.valid_all pr
  refine ⟨old.1,?_⟩
  simp only [reserved,List.forall_mem_append]
  exact ⟨⟨⟨old.2,h.batch_rows h.viewA h.leftA⟩,h.batch_rows h.viewB h.leftB⟩,
    h.batch_rows h.viewD h.leftD⟩

theorem Reserved.cost {pr : Prices} {k : ℕ} (h : Reserved t x y z w)
    (proof : Expanded.Proves (reserved pr) k) :
    (k : ℝ)*(t.n*t.n) ≤ 10000*t.C :=
  proof _ h.bounded_all h.payable_all (h.valid pr)

end Erdos917.Accounts
