import Erdos917.MatchingProgram

/-!
# The two exterior bills and their sum

After removing matching endpoints, use separate prices for
the two sides of each rectangle. Add the two inequalities
before replacing the exterior bills by their common upper bound.
-/

namespace Erdos917.Slots.Expanded
noncomputable section

def outsideLine (i j k h : ℕ) : Lin :=
  (1000*k) • (sizeAt i-2 • coverAt i) + (1000*h) • single j -
    (k*h) • (758 • X 0 - 1000 • (2 • costAt i + costAt j - X 1))

def outsideTerm (i j k h : ℕ) : Wide :=
  (4000000*k*h) • (extraPairs i + widen (radius i * (radius i-coverAt i)) +
    k • remainder i j - widen ((sizeAt i-2 • coverAt i) * single j)) +
    widen (outsideLine i j k h * outsideLine i j k h)

def withBills (b : Wide) (m : ℕ) : List Wide :=
  [b + m • remainingReach, b + m • remainingService, 7 • b + m • chainRest, b + m • widen balance]

def outsideRowsAt (k h : ℕ) : List Wide :=
  let m := 4000000*k*h*h
  let a := outsideTerm 0 1 k h
  let b := outsideTerm 1 0 k h
  withBills a m ++ withBills b m ++ withBills (a+b) m

end
end Erdos917.Slots.Expanded

namespace Erdos917.Accounts
open Slots Slots.Expanded

variable {t : Data} {x y z : Loss} {w L R : ℝ}

set_option maxHeartbeats 1200000 in
theorem ExtraView.outside_term {i j : ℕ} {s d : Side} {l : Loss} {p q f g H : ℝ}
    (a : ExtraView (t.expanded x y z) t i s l p q) (b : View t j d f g)
    (c : SplitSide s l t.n t.sum t.a.c t.u p q H (d.o-t.z) d.c) (k h : ℕ) :
    0 ≤ (outsideTerm i j k h).eval (t.expanded x y z) + (↑(4000000*k*h*h : ℕ) : ℝ)*H := by
  have rect := c.rest k h (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  simp only [outsideTerm,outsideLine,Form.eval_sub,Form.eval_add,Form.eval_scale,
    eval_widen,t.low,eval_product,a.remainder_eq b,a.extra_pairs,a.size,a.cover,
    a.rad,b.sing,a.cost,b.cost,t.X0,t.X1]
  push_cast
  unfold Side.available at rect
  linarith only [rect]

theorem Reserved.reach_rest (h : Reserved t x y z w) :
    t.left-w ≤ remainingReach.eval (t.expanded x y z) := by
  simp only [remainingReach,Form.eval_add,Form.eval_sub,Form.eval_scale,eval_widen,
    t.low,eval_product,h.balance_eq,t.X3,t.X4,h.first.off,h.second.off,h.third.off,
    h.viewA.f,h.viewB.f,h.viewD.f]
  push_cast
  linarith only [h.reach]

theorem Reserved.service_rest (h : Reserved t x y z w) :
    t.left-w ≤ remainingService.eval (t.expanded x y z) := by
  simp only [remainingService,Form.eval_add,Form.eval_sub,Form.eval_scale,eval_widen,
    t.low,eval_product,h.balance_eq,t.X0,t.X3,t.X4,t.weight,h.first.cover,h.second.cover,
    h.third.cover,h.viewA.g,h.viewB.g,h.viewD.g]
  push_cast
  linarith only [h.supply]

theorem Refined.bills (c : Refined t x y z w L R) (b : Wide) (m : ℕ)
    (pay : 0 ≤ b.eval (t.expanded x y z) + m*(t.left-w)) :
    ∀ r ∈ withBills b m, 0 ≤ r.eval (t.expanded x y z) := by
  have h := c.old
  have pos : 0 ≤ (m : ℝ) := Nat.cast_nonneg _
  simp only [withBills,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,
    and_true,Form.eval_add,Form.eval_scale,eval_widen,t.low,h.balance_eq]
  norm_num only [Nat.cast_ofNat]
  refine ⟨?_,?_,?_,?_⟩
  · linarith only [pay,mul_le_mul_of_nonneg_left h.reach_rest pos]
  · linarith only [pay,mul_le_mul_of_nonneg_left h.service_rest pos]
  · linarith only [pay,mul_le_mul_of_nonneg_left (h.chain_rest c.chain) pos]
  linarith only [pay,mul_nonneg pos h.non]

theorem Refined.outside_rows (c : Refined t x y z w L R) (k h : ℕ) :
    ∀ r ∈ outsideRowsAt k h, 0 ≤ r.eval (t.expanded x y z) := by
  have a := c.old.viewA.outside_term c.old.second c.split.left k h
  have b := c.old.viewB.outside_term c.old.first c.split.right k h
  have pos : 0 ≤ (↑(4000000*k*h*h : ℕ) : ℝ) := Nat.cast_nonneg _
  have costs := mul_le_mul_of_nonneg_left c.split.combined pos
  simp only [outsideRowsAt,List.forall_mem_append]
  refine ⟨⟨c.bills _ _ ?_, c.bills _ _ ?_⟩,c.bills _ _ ?_⟩
  · linarith only [costs,a,mul_nonneg pos c.split.nonRight]
  · linarith only [costs,b,mul_nonneg pos c.split.nonLeft]
  rw [Form.eval_add]
  linarith only [costs,a,b]

end Erdos917.Accounts