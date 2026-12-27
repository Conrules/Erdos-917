import Erdos917.ChainTriangle
import Erdos917.FanTransfer

/-!
# Quadratic constraints from restoration of forced colors

We keep the previous common-neighborhood bounds as well as the
one obtained by counting chains. The same exterior budget is used
for each individual comparison.
-/

namespace Erdos917.Slots.Expanded
noncomputable section

def chainRest : Wide :=
  widen (7 • balance-X 4 * (12 • X 0-7 • sumCosts-4 • X 5-7 • X 3))

def chainBatch (i : ℕ) : Wide := 7 • earned i + 100 • chainRest

def chainFan (i j k : ℕ) : List Wide :=
  if k = 0 then [] else [7 • fanTerm i j k + (4000000*k) • chainRest]

def chains (pr : Prices) (ks ps : List ℕ) : Rows where
  lines := (fans pr ks ps).lines
  bounds := (fans pr ks ps).bounds ++ [chainRest,chainBatch 0,chainBatch 1,chainBatch 2] ++
    ps.flatMap (chainFan 0 1) ++ ps.flatMap (chainFan 1 0)

end
end Erdos917.Slots.Expanded

namespace Erdos917.Accounts
open Slots Slots.Expanded

variable {t : Data} {x y z : Loss} {w : ℝ}

theorem Reserved.chain_rest (h : Reserved t x y z w) (p : ChainPayment t w) :
    7*(t.left-w) ≤ chainRest.eval (t.expanded x y z) := by
  simp only [chainRest,eval_widen,t.low,Form.eval_sub,Form.eval_scale,eval_product,
    h.balance_eq,t.X0,t.X3,t.X4,t.X5,t.total]
  push_cast
  unfold ChainPayment at p
  linarith only [p]

theorem Reserved.chain_batch (h : Reserved t x y z w) (p : ChainPayment t w)
    {i : ℕ} {s : Side} {l : Loss} {c d : ℝ}
    (a : ExtraView (t.expanded x y z) t i s l c d)
    (pay : s.batch t.n t.a.c + w ≤ t.left + s.D) :
    0 ≤ (chainBatch i).eval (t.expanded x y z) := by
  simp only [chainBatch,earned,Form.eval_add,Form.eval_sub,Form.eval_scale,
    eval_widen,t.low,a.extra,a.batch_amount]
  push_cast
  linarith only [pay,h.chain_rest p]

theorem Reserved.chain_fan (h : Reserved t x y z w) (p : ChainPayment t w)
    {i j : ℕ} {s d : Side} {l : Loss} {A B C D : ℝ}
    (a : ExtraView (t.expanded x y z) t i s l A B) (b : View t j d C D)
    (f : FanSide s l t.n t.a.c t.u A B (t.left-w) (d.o-t.z) d.c) (k : ℕ) :
    ∀ e ∈ chainFan i j k, 0 ≤ e.eval (t.expanded x y z) := by
  by_cases eq : k = 0
  · simp [chainFan,eq]
  have pos : 0 < (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero eq
  simp only [chainFan,if_neg eq,List.forall_mem_singleton,Form.eval_add,
    Form.eval_scale,a.fan_term b]
  push_cast
  linarith only [fan_scalar f pos,mul_le_mul_of_nonneg_left (h.chain_rest p) pos.le]

theorem Reserved.chains_valid (h : Reserved t x y z w) (j : JointBound t z)
    (f : Fan t x y w) (p : ChainPayment t w) (le : w ≤ t.left)
    (pr : Prices) (ks ps : List ℕ) :
    (chains pr ks ps).Valid (t.expanded x y z) := by
  have old := h.fans_valid j f pr ks ps
  refine ⟨old.1,?_⟩
  simp only [chains,List.forall_mem_append,List.forall_mem_cons,List.not_mem_nil,
    false_implies,implies_true,and_true]
  have base : 0 ≤ chainRest.eval (t.expanded x y z) := by linarith only [h.chain_rest p,le]
  refine ⟨⟨⟨old.2,base,h.chain_batch p h.viewA h.leftA,h.chain_batch p h.viewB h.leftB,
    h.chain_batch p h.viewD h.leftD⟩,?_⟩,?_⟩
  · intro r hr
    obtain ⟨k,_,mem⟩ := List.mem_flatMap.mp hr
    exact h.chain_fan p h.viewA h.second f.left k r mem
  intro r hr
  obtain ⟨k,_,mem⟩ := List.mem_flatMap.mp hr
  exact h.chain_fan p h.viewB h.first f.right k r mem

end Erdos917.Accounts