import Erdos917.ProgramTransfer
import Erdos917.MarkedProgram
import Erdos917.MarkedCost

/-!
# Verifying the additional rows and returning to the original scale

The shore records retain the cardinality of a matching in the
original graph. Its edges can be used in the marked inequality
whether or not they survive in the trimmed graph.
-/

namespace Erdos917.Accounts
open Slots SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {a b c : V} {t : Data}

structure Marked (t : Data) : Prop extends Sound t where
  common_mark : t.u*(2*t.n-t.sum-t.a.c-t.d.c) ≤ t.left
  mark_a : t.a.m*(2*t.n-t.sum-t.a.c-t.b.c) ≤ t.a.D
  mark_b : t.b.m*(2*t.n-t.sum-t.b.c-t.a.c) ≤ t.b.D
  mark_d : t.d.m*(2*t.n-t.sum-t.d.c-t.a.c) ≤ t.d.D

theorem Marked.rows (h : Marked t) : markedRows.Valid t.values := by
  refine ⟨h.valid.1,?_⟩
  simp only [markedRows,List.forall_mem_append]
  refine ⟨h.valid.2,?_⟩
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true,
    Form.eval_sub,Form.eval_scale,eval_product,markedGap,t.X0,t.X4,t.total,h.balance_eq,
    h.first.cover,h.second.cover,h.third.cover,h.first.cost,h.second.cost,h.third.cost,
    h.first.extra,h.second.extra,h.third.extra]
  push_cast
  exact ⟨sub_nonneg.mpr h.common_mark,sub_nonneg.mpr h.mark_a,sub_nonneg.mpr h.mark_b,
    sub_nonneg.mpr h.mark_d⟩

theorem marked_of_shores (h : GreedyTriangle F a b c) (crit : EdgeCritical G 5)
    (pair : Coupled G F) (le : F ≤ G) (low : totalCost F 4 < 0.398*(Fintype.card V : ℝ)^2)
    {m₁ b₁ q₁ m₂ b₂ q₂ m₃ b₃ q₃ : ℕ}
    (u₁ : ShoreData G F a (shore F a b c) m₁ b₁ q₁)
    (u₂ : ShoreData G F b (shore F b c a) m₂ b₂ q₂)
    (u₃ : ShoreData G F c (shore F c a b) m₃ b₃ q₃) :
    Marked (graphData F a b c m₁ b₁ q₁ m₂ b₂ q₂ m₃ b₃ q₃) := by
  have p := h.toAnchorTriple
  have q := p.rotate
  have r := q.rotate
  have ma (z) (_ : z ∈ shore F a b c) := h.first z
  have mb (z) (hz : z ∈ shore F b c a) :=
    h.second z ((mem_outNbr F).mpr ((mem_shore F).mp hz).2.2.2)
  have mc (z) (hz : z ∈ shore F c a b) :=
    h.third z (mem_inter.mpr ⟨(mem_outNbr F).mpr ((mem_shore F).mp hz).2.2.1,
      (mem_outNbr F).mpr ((mem_shore F).mp hz).2.2.2⟩)
  refine ⟨sound_of_shores h crit pair le low u₁ u₂ u₃,?_,?_,?_,?_⟩
  · simp only [Data.left,Data.base,Data.sum,graphData,side]
    rw [shore_swap F b c a]
    have base := h.marked_common crit pair le
    unfold shoreExtra at base
    linarith only [base]
  · exact u₁.marked p crit pair le ma
  · have u₂' : ShoreData G F b (shore F b a c) m₂ b₂ q₂ := by
      rw [shore_swap F b a c]
      exact u₂
    have mb' : ∀ z ∈ shore F b a c, cost F 4 b ≤ cost F 4 z := by
      rw [shore_swap F b a c]
      exact mb
    simp only [graphData,side,Data.sum]
    rw [shore_swap F b c a]
    linarith only [u₂'.marked p.flip crit pair le mb']
  · simp only [graphData,side,Data.sum]
    linarith only [u₃.marked r crit pair le mc]

theorem marked_triangle (h : GreedyTriangle F a b c) (crit : EdgeCritical G 5)
    (pair : Coupled G F) (le : F ≤ G) (low : totalCost F 4 < 0.398*(Fintype.card V : ℝ)^2) :
    ∃ t : Data, Marked t ∧ t.n = (Fintype.card V : ℝ)+2 ∧
      t.C = totalCost F 4 + 2*cost F 4 c := by
  have p := h.toAnchorTriple
  have q := p.rotate
  have r := q.rotate
  obtain ⟨m₁,b₁,q₁,u₁⟩ := p.data crit pair.narrow le
  obtain ⟨m₂,b₂,q₂,u₂⟩ := q.data crit pair.narrow le
  obtain ⟨m₃,b₃,q₃,u₃⟩ := r.data crit pair.narrow le
  exact ⟨_,marked_of_shores h crit pair le low u₁ u₂ u₃,rfl,rfl⟩

theorem Marked.cost_bound {k : ℕ} (h : Marked t) (proof : Proves markedRows k) :
    (k : ℝ)*(t.n*t.n) ≤ 10000*t.C :=
  proof t.values h.bounded h.payable h.rows

universe u

theorem marked_program_cost {k : ℕ} {D : ℝ} (proof : Proves markedRows k)
    (lo : 0.3 ≤ D) (hi : D ≤ 0.398) (coef : 10000*D ≤ (k : ℝ)) :
    CoupledTriangleCost.{u} D := by
  intro V _ G F a b c h crit pair le pos
  rcases lt_or_ge (totalCost F 4) (0.398*(Fintype.card V : ℝ)^2) with low | enough
  · obtain ⟨t,ok,n,C⟩ := marked_triangle h crit pair le low
    have bound := (mul_le_mul_of_nonneg_right coef (mul_self_nonneg t.n)).trans (ok.cost_bound proof)
    rw [n,C] at bound
    linarith only [bound,h.last_bound low,pos,lo,mul_le_mul_of_nonneg_right lo pos.le]
  exact (mul_le_mul_of_nonneg_right hi (sq_nonneg _)).trans enough

end Erdos917.Accounts
