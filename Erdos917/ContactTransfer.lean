import Erdos917.CoverCap
import Erdos917.ContactProgram
import Erdos917.SharedBound

/-!
# Verifying all inequalities used in the contact certificate

The same choice of the three shore records satisfies all bounds,
including the two cover estimates, the contact estimates and the
shared-color inequality.
-/

namespace Erdos917.Accounts
open Slots SimpleGraph Finset
open scoped Classical

structure CoverBounds (s : Side) (u p q : ℝ) : Prop where
  degree : s.demand u p q ≤ 2*s.D+s.m*s.c
  joint : s.demand u p q ≤ s.D+s.m*(s.y+s.q-s.m)

structure FullContact (t : Data) : Prop extends ContactData t where
  firstSide : CoverBounds t.a t.u t.ab t.da
  secondSide : CoverBounds t.b t.u t.bd t.ab
  thirdSide : CoverBounds t.d t.u t.da t.bd
  shared : SharedBound t

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {a b c : V}
    {t : Data} {i : ℕ} {s : Side} {p q : ℝ}

theorem cover_bounds (h : AnchorTriple F a b c) (crit : EdgeCritical G 5)
    (nar : Narrow G F) (le : F ≤ G) {m k r : ℕ}
    (d : ShoreData G F a (shore F a b c) m k r)
    (minimum : ∀ z ∈ shore F a b c, cost F 4 a ≤ cost F 4 z) :
    CoverBounds (side F a b c m k r) (common3 F a b c).card
      (between F a b c) (between F c a b) := by
  constructor <;> simp only [Side.demand,side,between] <;>
    rw [holes_reverse F (shore F c a b),shore_swap F a c b]
  · exact d.cap_estimate h crit nar le minimum
  exact d.joint_estimate h crit nar le

theorem full_contact_of_shores (h : GreedyTriangle F a b c) (crit : EdgeCritical G 5)
    (pair : Coupled G F) (le : F ≤ G) (low : totalCost F 4 < 0.398*(Fintype.card V : ℝ)^2)
    {m₁ b₁ q₁ m₂ b₂ q₂ m₃ b₃ q₃ : ℕ}
    (u₁ : ShoreData G F a (shore F a b c) m₁ b₁ q₁)
    (u₂ : ShoreData G F b (shore F b c a) m₂ b₂ q₂)
    (u₃ : ShoreData G F c (shore F c a b) m₃ b₃ q₃) :
    FullContact (graphData F a b c m₁ b₁ q₁ m₂ b₂ q₂ m₃ b₃ q₃) := by
  have p := h.toAnchorTriple
  have q := p.rotate
  have r := q.rotate
  have ma (z) (_ : z ∈ shore F a b c) := h.first z
  have mb (z) (hz : z ∈ shore F b c a) :=
    h.second z ((mem_outNbr F).mpr ((mem_shore F).mp hz).2.2.2)
  have mc (z) (hz : z ∈ shore F c a b) :=
    h.third z (mem_inter.mpr ⟨(mem_outNbr F).mpr ((mem_shore F).mp hz).2.2.1,
      (mem_outNbr F).mpr ((mem_shore F).mp hz).2.2.2⟩)
  have a₁ := cover_bounds p crit pair.narrow le u₁ ma
  have a₂ := cover_bounds q crit pair.narrow le u₂ mb
  have a₃ := cover_bounds r crit pair.narrow le u₃ mc
  rw [common3_rotate F a b c] at a₂
  rw [common3_rotate F b c a,common3_rotate F a b c] at a₃
  exact ⟨contact_of_shores h crit pair le low u₁ u₂ u₃,a₁,a₂,a₃,
    shared_of_shores h crit pair le low u₁ u₂ u₃⟩

theorem View.cover_rows (v : View t i s p q) (b : CoverBounds s t.u p q) :
    0 ≤ (degreeRow i).eval t.values ∧ 0 ≤ (jointRow i).eval t.values := by
  have dem : (need i).eval t.values = s.demand t.u p q := by
    simp only [need,Form.eval_sub,Form.eval_add,eval_product,v.size,v.cost,v.out,v.back,
      v.off,v.cover,t.X4,Side.demand]
  simp only [degreeRow,jointRow,Form.eval_add,Form.eval_sub,Form.eval_scale,eval_product,
    dem,v.extra,v.cost,v.cover,v.size,v.off]
  push_cast
  constructor
  · linarith only [b.degree]
  linarith only [b.joint]

theorem FullContact.rows (h : FullContact t) : contactRows.Valid t.values := by
  have old := h.toMarked.rows
  refine ⟨old.1,?_⟩
  simp only [contactRows,List.forall_mem_append]
  refine ⟨⟨old.2,?_⟩,?_⟩
  · simp only [neighborhoodBounds,List.forall_mem_cons,List.not_mem_nil,false_implies,
      implies_true,and_true,Form.eval_add,Form.eval_sub,Form.eval_scale,eval_product,
      h.balance_eq,t.X0,t.X3,t.X4,t.weight,h.first.cover,h.second.cover,h.third.cover,
      h.first.off,h.second.off,h.third.off]
    push_cast
    exact ⟨sub_nonneg.mpr h.by_service,sub_nonneg.mpr h.by_inactive⟩
  have l := h.first.cover_rows h.firstSide
  have r := h.second.cover_rows h.secondSide
  have d := h.third.cover_rows h.thirdSide
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  refine ⟨l.1,r.1,d.1,l.2,r.2,d.2,?_⟩
  simp only [sharedRow,radius,Slots.allowance,Form.eval_add,Form.eval_sub,Form.eval_scale,
    eval_product,h.balance_eq,t.X0,t.X3,t.X4,t.X5,t.weight,h.first.cover,h.second.cover,
    h.third.over,h.third.size,h.third.off,h.second.cost]
  push_cast
  exact h.shared

theorem full_contact_triangle (h : GreedyTriangle F a b c) (crit : EdgeCritical G 5)
    (pair : Coupled G F) (le : F ≤ G) (low : totalCost F 4 < 0.398*(Fintype.card V : ℝ)^2) :
    ∃ t : Data, FullContact t ∧ t.n = (Fintype.card V : ℝ)+2 ∧
      t.C = totalCost F 4 + 2*cost F 4 c := by
  have p := h.toAnchorTriple
  have q := p.rotate
  have r := q.rotate
  obtain ⟨m₁,b₁,q₁,u₁⟩ := p.data crit pair.narrow le
  obtain ⟨m₂,b₂,q₂,u₂⟩ := q.data crit pair.narrow le
  obtain ⟨m₃,b₃,q₃,u₃⟩ := r.data crit pair.narrow le
  exact ⟨_,full_contact_of_shores h crit pair le low u₁ u₂ u₃,rfl,rfl⟩

theorem FullContact.contact_bound {k : ℕ} (h : FullContact t) (proof : Proves contactRows k) :
    (k : ℝ)*(t.n*t.n) ≤ 10000*t.C :=
  proof t.values h.bounded h.payable h.rows

universe u

theorem contact_program_cost {k : ℕ} {D : ℝ} (proof : Proves contactRows k)
    (lo : 0.3 ≤ D) (hi : D ≤ 0.398) (coef : 10000*D ≤ (k : ℝ)) :
    CoupledTriangleCost.{u} D := by
  intro V _ G F a b c h crit pair le pos
  rcases lt_or_ge (totalCost F 4) (0.398*(Fintype.card V : ℝ)^2) with low | enough
  · obtain ⟨t,ok,n,C⟩ := full_contact_triangle h crit pair le low
    have bound := (mul_le_mul_of_nonneg_right coef (mul_self_nonneg t.n)).trans (ok.contact_bound proof)
    rw [n,C] at bound
    linarith only [bound,h.last_bound low,pos,lo,mul_le_mul_of_nonneg_right lo pos.le]
  exact (mul_le_mul_of_nonneg_right hi (sq_nonneg _)).trans enough

end Erdos917.Accounts
