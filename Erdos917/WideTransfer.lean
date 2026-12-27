import Erdos917.WideSide

/-!
# From the enlarged system to the greedy triangle bound
-/

namespace Erdos917.Accounts
open Slots SimpleGraph
open scoped Classical

variable {t : Data} {x y z : Loss} {prices : Expanded.Prices}
    {V : Type*} [Fintype V] {G F : SimpleGraph V} {a b c : V}

namespace Combined

theorem viewA (h : Combined t x y z) :
    ExtraView (t.expanded x y z) t 0 t.a x t.ab t.da :=
  ⟨h.first,t.low _ _ _,rfl,rfl,rfl⟩

theorem viewB (h : Combined t x y z) :
    ExtraView (t.expanded x y z) t 1 t.b y t.bd t.ab :=
  ⟨h.second,t.low _ _ _,rfl,rfl,rfl⟩

theorem viewD (h : Combined t x y z) :
    ExtraView (t.expanded x y z) t 2 t.d z t.da t.bd :=
  ⟨h.third,t.low _ _ _,rfl,rfl,rfl⟩

theorem payable_all (h : Combined t x y z) : Expanded.Payable (t.expanded x y z) := by
  intro i hi
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
  · exact h.viewA.price h.sideA h.a
  · exact h.viewB.price h.sideB h.b
  exact h.viewD.price h.sideD h.d

theorem total_rows (h : Combined t x y z) :
    ∀ r ∈ Expanded.totals, 0 ≤ r.eval (t.expanded x y z) := by
  simp only [Expanded.totals,List.forall_mem_cons,List.not_mem_nil,false_implies,
    implies_true,and_true,Form.eval_add,Form.eval_sub,Form.eval_scale,eval_widen,t.low,
    eval_product,h.balance_eq,t.X0,t.X3,t.X4,t.weight,h.first.cover,h.second.cover,
    h.third.cover,h.first.off,h.second.off,h.third.off,h.viewA.f,h.viewB.f,h.viewD.f,
    h.viewA.g,h.viewB.g,h.viewD.g]
  push_cast
  constructor
  · linarith only [h.inactive]
  linarith only [h.service]

theorem valid_all (h : Combined t x y z) (pr : Expanded.Prices) :
    (Expanded.program pr).Valid (t.expanded x y z) := by
  have old := h.toFullContact.rows
  constructor
  · rw [Data.low]
    exact old.1
  simp only [Expanded.program,List.forall_mem_append]
  refine ⟨⟨⟨⟨?_,h.total_rows⟩,h.viewA.rows h.sideA ?_ pr⟩,h.viewB.rows h.sideB ?_ pr⟩,
    h.viewD.rows h.sideD ?_ pr⟩
  · intro r hr
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hr
    rw [eval_widen,Data.low]
    exact old.2 _ hq
  all_goals
    simp only [markedGap,Form.eval_sub,Form.eval_scale,t.X0,t.total,h.first.cost,
      h.second.cost,h.third.cost]
    push_cast
    rfl

theorem cost_bound {k : ℕ} (h : Combined t x y z)
    (proof : Expanded.Proves (Expanded.program prices) k) :
    (k : ℝ)*(t.n*t.n) ≤ 10000*t.C :=
  proof _ h.bounded_all h.payable_all (h.valid_all prices)

end Combined

theorem combined_triangle (h : GreedyTriangle F a b c) (crit : EdgeCritical G 5)
    (pair : Coupled G F) (le : F ≤ G) (low : totalCost F 4 < 0.398*(Fintype.card V : ℝ)^2) :
    ∃ (t : Data) (x y z : Loss), Combined t x y z ∧ t.n = (Fintype.card V : ℝ)+2 ∧
      t.C = totalCost F 4 + 2*cost F 4 c := by
  have p := h.toAnchorTriple
  have q := p.rotate
  have r := q.rotate
  obtain ⟨m₁,b₁,q₁,u₁⟩ := p.data crit pair.narrow le
  obtain ⟨m₂,b₂,q₂,u₂⟩ := q.data crit pair.narrow le
  obtain ⟨m₃,b₃,q₃,u₃⟩ := r.data crit pair.narrow le
  exact ⟨_,_,_,_,combined_of_shores h crit pair le low u₁ u₂ u₃,rfl,rfl⟩

universe u

theorem expanded_program_cost {k : ℕ} {D : ℝ} (proof : Expanded.Proves (Expanded.program prices) k)
    (lo : 0.3 ≤ D) (hi : D ≤ 0.398) (coef : 10000*D ≤ (k : ℝ)) :
    CoupledTriangleCost.{u} D := by
  intro V _ G F a b c h crit pair le pos
  rcases lt_or_ge (totalCost F 4) (0.398*(Fintype.card V : ℝ)^2) with low | enough
  · obtain ⟨t,x,y,z,ok,n,C⟩ := combined_triangle h crit pair le low
    have bound := (mul_le_mul_of_nonneg_right coef (mul_self_nonneg t.n)).trans (ok.cost_bound proof)
    rw [n,C] at bound
    linarith only [bound,h.last_bound low,pos,lo,mul_le_mul_of_nonneg_right lo pos.le]
  exact (mul_le_mul_of_nonneg_right hi (sq_nonneg _)).trans enough

end Erdos917.Accounts
