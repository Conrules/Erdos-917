import Erdos917.TriangleFloor
import Erdos917.FloorRows

/-!
# Reading the integer program in the arbitrary-triangle account
-/

namespace Erdos917.Accounts
open Slots

variable {t : Data} {i j k : ℕ} {s r : Side} {p q w z other : ℝ}

theorem uniform_view (good : UniformSide s t.n t.sum t.u t.z p q other)
    (hc : (costAt i).eval t.values = s.c)
    (hs : (single i).eval t.values = s.o-t.z)
    (hm : (coverAt i).eval t.values = s.m)
    (hb : (rankAt i).eval t.values = s.b)
    (hr : (inactive i).eval t.values = s.q)
    (hd : (excess i).eval t.values = s.D)
    (hn : (Slots.missing i).eval t.values = p)
    (hp : (Slots.missing ((i+2)%3)).eval t.values = q) :
    View t i s p q := by
  have ho : (overlapAt i).eval t.values = s.o := by
    rw [overlapAt,Form.eval_add,hs,t.X5,sub_add_cancel]
  refine ⟨hc,hs,ho,?_,hm,hb,hr,hd,hn,hp⟩
  rw [sizeAt,Form.eval_add,Form.eval_sub,hc,t.weight,ho,← good.count]

theorem Uniform.first (h : Uniform t) : View t 0 t.a t.ab t.da :=
  uniform_view h.a rfl rfl rfl rfl rfl rfl rfl rfl

theorem Uniform.second (h : Uniform t) : View t 1 t.b t.bd t.ab :=
  uniform_view h.b rfl rfl rfl rfl rfl rfl rfl rfl

theorem Uniform.third (h : Uniform t) : View t 2 t.d t.da t.bd := by
  refine uniform_view h.d rfl ?_ rfl rfl rfl rfl rfl rfl
  change t.sum+t.u-t.n-(2:ℕ)*t.z-(t.a.o-t.z)-(t.b.o-t.z) = t.d.o-t.z
  push_cast
  linarith only [h.overlap]

theorem View.basic_lines (v : View t i s p q) (h : UniformSide s t.n t.sum t.u t.z p q other) :
    ∀ a ∈ localLines i, 0 ≤ a.eval t.values := by
  simp only [localLines,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,
    and_true,Form.eval_sub,Form.eval_add,Form.eval_scale,v.sing,v.cover,v.rank,v.off,
    v.size,v.cost]
  push_cast
  exact ⟨sub_nonneg.mpr h.over,h.nonneg,sub_nonneg.mpr h.cover,sub_nonneg.mpr h.rank,
    by linarith only [h.fit],sub_nonneg.mpr h.lower⟩

theorem View.basic_bounds (v : View t i s p q) (a : View t j r w z)
    (h : UniformSide s t.n t.sum t.u t.z p q other) (cross : Cross s r t.n p) :
    ∀ b ∈ localBounds i j, 0 ≤ b.eval t.values := by
  simp only [localBounds,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,
    and_true,Form.eval_sub,eval_product,v.extra,v.out,v.rank,a.rank,v.cover,a.cover,
    v.off,a.off]
  exact ⟨h.extra,by linarith only [cross.forward],by linarith only [cross.reverse]⟩

theorem Data.floor_value (t : Data) :
    Floor.price.eval t.values = 1000*thresholdCost t.n t.sum := by
  rw [Floor.price,Form.eval_sub,Form.eval_scale,Form.eval_scale,t.total,t.X0,thresholdCost]
  push_cast
  ring

theorem View.uniform_lines (v : View t i s p q)
    (h : UniformSide s t.n t.sum t.u t.z p q other) :
    ∀ a ∈ Floor.sideLines i, 0 ≤ a.eval t.values := by
  simp only [Floor.sideLines,List.forall_mem_append]
  refine ⟨v.basic_lines h,?_⟩
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true,
    Form.eval_sub,Form.eval_scale,Form.eval_add,t.X0,t.X4,v.size,t.floor_value]
  push_cast
  linarith only [h.common]

theorem View.uniform_rows (v : View t i s p q) (a : View t j r w z)
    (h : UniformSide s t.n t.sum t.u t.z p q other) (cross : Cross s r t.n p)
    (eq : (costAt k).eval t.values = other) :
    ∀ b ∈ Floor.sideRows i j k, 0 ≤ b.eval t.values := by
  simp only [Floor.sideRows,List.forall_mem_append]
  refine ⟨v.basic_bounds a h cross,?_⟩
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true,
    Form.eval_sub,Form.eval_add,Form.eval_scale,eval_product,v.extra,v.out,v.back,v.cost,
    v.size,v.cover,v.off,t.floor_value,t.total,t.X0,t.X4,eq]
  push_cast
  exact ⟨by linarith only [h.mark],by linarith only [h.privateBound]⟩

theorem Uniform.rows (h : Uniform t) : Slots.Floor.initial.Valid t.values := by
  have fa := h.first
  have fb := h.second
  have fc := h.third
  constructor
  · simp only [Floor.initial,List.forall_mem_append]
    refine ⟨⟨⟨?_,fa.uniform_lines h.a⟩,fb.uniform_lines h.b⟩,fc.uniform_lines h.d⟩
    simp only [and_true,List.forall_mem_cons,List.not_mem_nil,false_implies,
      implies_true,Form.eval_sub,Form.eval_scale,t.X0,t.X1,t.X2,t.X3,t.X4,t.X5,t.floor_value]
    push_cast
    exact ⟨h.u0.trans h.un,by linarith only [h.floor],sub_nonneg.mpr h.ab,sub_nonneg.mpr h.bd,
      h.u0,h.z0⟩
  have ha := fa.uniform_rows fb h.a h.abPair fb.cost
  have hb := fb.uniform_rows fc h.b h.bdPair fa.cost
  have hd := fc.uniform_rows fa h.d h.daPair fa.cost
  have C : (A 0).eval t.values = t.C := rfl
  simp only [Floor.initial,List.forall_mem_append]
  refine ⟨⟨⟨?_,ha⟩,hb⟩,hd⟩
  simp only [and_true,List.forall_mem_cons,
    List.not_mem_nil,false_implies,implies_true,Floor.room,Form.eval_sub,Form.eval_add,
    Form.eval_scale,eval_product,C,t.floor_value,t.X0,t.X4,t.weight,fa.extra,fb.extra,fc.extra,
    fa.cover,fb.cover,fc.cover,fa.off,fb.off,fc.off]
  push_cast
  exact ⟨by linarith only [h.service],by linarith only [h.inactive]⟩

end Erdos917.Accounts