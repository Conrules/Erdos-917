import Erdos917.FanBound
import Erdos917.JointProgram

/-!
# Quadratic rows for the two single-anchor classes

Each comparison uses a different lower bound for the common
excess. The integer parameter k is the common price on the two
endpoint sets, after canceling its square.
-/

namespace Erdos917.Slots.Expanded
noncomputable section

def fanLine (i j k : ℕ) : Lin :=
  1000 • sizeAt i + 1000 • single j +
    k • (1000 • (costAt i + costAt j + costAt i - X 1) - 711 • X 0)

def fanTerm (i j k : ℕ) : Wide :=
  4000000 • (widen (excess i) + arcs i - widen (need i) - lost i +
    widen (radius i * (radius i-coverAt i)) - widen (sizeAt i * single j) +
    k • widen (excess i)) + widen (fanLine i j k * fanLine i j k)

def fanRows (i j k : ℕ) : List Wide :=
  if k = 0 then [] else
    [fanTerm i j k + (4000000*k) • remainingService,
     fanTerm i j k + (4000000*k) • remainingReach,
     3 • fanTerm i j k + (4000000*k) • remainingQuartet]

def fans (pr : Prices) (ks ps : List ℕ) : Rows where
  lines := (joint pr ks).lines
  bounds := (joint pr ks).bounds ++ ps.flatMap (fanRows 0 1) ++ ps.flatMap (fanRows 1 0)

end
end Erdos917.Slots.Expanded

namespace Erdos917.Accounts
open Slots Slots.Expanded

variable {t : Data} {x y z : Loss} {w : ℝ}

theorem fan_scalar {s : Side} {l : Loss} {n a u p q H Y center k : ℝ}
    (f : FanSide s l n a u p q H Y center) (hk : 0 < k) :
    0 ≤ 4000000*(s.available l u p q-s.y*Y+k*s.D) +
      (1000*s.y+1000*Y+k*(1000*(s.c+center+s.c-a)-711*n))^2 + 4000000*k*H := by
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hk)
  linarith only [f k k hk.le hk.le]

theorem ExtraView.fan_term {i j : ℕ} {s d : Side} {l : Loss} {p q r u : ℝ}
    (a : ExtraView (t.expanded x y z) t i s l p q) (b : View t j d r u) (k : ℕ) :
    (fanTerm i j k).eval (t.expanded x y z) =
      4000000*(s.available l t.u p q-s.y*(d.o-t.z)+k*s.D) +
      (1000*s.y+1000*(d.o-t.z)+k*(1000*(s.c+d.c+s.c-t.a.c)-711*t.n))^2 := by
  simp only [fanTerm,fanLine,Form.eval_add,Form.eval_sub,Form.eval_scale,eval_widen,t.low,
    eval_product,a.extra,a.J,a.f,a.dem,a.rad,a.cover,a.size,a.cost,b.sing,b.cost,t.X0,t.X1]
  push_cast
  unfold Side.available
  ring

theorem Reserved.fan_rows (h : Reserved t x y z w) {i j : ℕ} {s d : Side} {l : Loss}
    {p q r u : ℝ} (a : ExtraView (t.expanded x y z) t i s l p q) (b : View t j d r u)
    (f : FanSide s l t.n t.a.c t.u p q (t.left-w) (d.o-t.z) d.c) (k : ℕ) :
    ∀ e ∈ fanRows i j k, 0 ≤ e.eval (t.expanded x y z) := by
  by_cases eq : k = 0
  · simp [fanRows,eq]
  have pos : 0 < (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero eq
  have pay := fan_scalar f pos
  simp only [fanRows,if_neg eq,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,
    and_true,a.fan_term b,remainingReach,remainingService,remainingQuartet,Form.eval_add,
    Form.eval_sub,Form.eval_scale,eval_widen,t.low,eval_product,h.balance_eq,t.X0,t.X3,t.X4,
    t.X5,t.total,t.weight,h.first.cover,h.second.cover,h.third.cover,h.first.off,h.second.off,
    h.third.off,h.viewA.f,h.viewB.f,h.viewD.f,h.viewA.g,h.viewB.g,h.viewD.g]
  push_cast
  refine ⟨?_,?_,?_⟩
  · linarith only [pay,mul_le_mul_of_nonneg_left h.supply pos.le]
  · linarith only [pay,mul_le_mul_of_nonneg_left h.reach pos.le]
  linarith only [pay,mul_le_mul_of_nonneg_left h.quartet pos.le]

theorem Reserved.fans_valid (h : Reserved t x y z w) (j : JointBound t z)
    (f : Fan t x y w) (pr : Prices) (ks ps : List ℕ) :
    (fans pr ks ps).Valid (t.expanded x y z) := by
  have old := h.joint_valid j pr ks
  refine ⟨old.1,?_⟩
  simp only [fans,List.forall_mem_append]
  refine ⟨⟨old.2,?_⟩,?_⟩
  · intro r hr
    obtain ⟨k,_,mem⟩ := List.mem_flatMap.mp hr
    exact h.fan_rows h.viewA h.second f.left k r mem
  intro r hr
  obtain ⟨k,_,mem⟩ := List.mem_flatMap.mp hr
  exact h.fan_rows h.viewB h.first f.right k r mem

end Erdos917.Accounts