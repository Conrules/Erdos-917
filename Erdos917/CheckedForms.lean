import Erdos917.QuadraticSlots

/-!
# Linear and quadratic forms with a checked encoding

Every form has a real interpretation and a code. The proof field
links the two for all assignments at once. The width 120 gives
119 magnitude bits and one sign test per slot.
-/

namespace Erdos917.Slots
open Radix

abbrev width : ℕ := 119

structure Form (n : ℕ) (tag : ℕ → ℕ) (vars : Values → ℕ → ℝ) where
  code : Code
  eval : Values → ℝ
  valid : ∀ v, Represents width n tag (vars v) code (eval v)

abbrev Lin := Form 17 mark Values.x
abbrev Quad := Form 406 id Values.y

noncomputable section

namespace Form
variable {n : ℕ} {tag : ℕ → ℕ} {vars : Values → ℕ → ℝ}

instance : Zero (Form n tag vars) := ⟨⟨.zero,fun _ => 0,fun _ => .zero⟩⟩

instance : Add (Form n tag vars) := ⟨fun p q =>
  ⟨p.code.plus q.code,fun v => p.eval v + q.eval v,fun v => (p.valid v).plus (q.valid v)⟩⟩

instance : Sub (Form n tag vars) := ⟨fun p q =>
  ⟨p.code.minus q.code,fun v => p.eval v - q.eval v,fun v => (p.valid v).minus (q.valid v)⟩⟩

instance : Neg (Form n tag vars) := ⟨fun p =>
  ⟨p.code.flip,fun v => -p.eval v,fun v => (p.valid v).flip⟩⟩

instance : SMul ℕ (Form n tag vars) := ⟨fun k p =>
  ⟨p.code.scale k,fun v => k*p.eval v,fun v => (p.valid v).scale k⟩⟩

@[simp] theorem eval_zero (v : Values) : (0 : Form n tag vars).eval v = 0 := rfl
@[simp] theorem eval_add (a b : Form n tag vars) (v : Values) :
    (a+b).eval v = a.eval v + b.eval v := rfl
@[simp] theorem eval_sub (a b : Form n tag vars) (v : Values) :
    (a-b).eval v = a.eval v - b.eval v := rfl
@[simp] theorem eval_neg (a : Form n tag vars) (v : Values) :
    (-a).eval v = -a.eval v := rfl
@[simp] theorem eval_scale (k : ℕ) (a : Form n tag vars) (v : Values) :
    (k • a).eval v = k*a.eval v := rfl

end Form

instance : HMul Lin Lin Quad := ⟨fun p q =>
  ⟨.product 17 p.code q.code,fun v => p.eval v * q.eval v,
    fun v => (p.valid v).product (q.valid v) sum_lt v.matches⟩⟩

@[simp] theorem eval_product (p q : Lin) (v : Values) :
    (p*q).eval v = p.eval v * q.eval v := rfl

def X (i : ℕ) : Lin :=
  if h : i < 17 then
    ⟨.unit width (mark i),fun v => v.x i,fun _ => Represents.unit h⟩
  else 0

def A (i : ℕ) : Quad :=
  if h : i < 7 then
    ⟨.unit width (399+i),fun v => v.aux i,fun v => by
      rw [← v.aux_eq i]
      exact Represents.unit (i := 399+i) (by omega)⟩
  else 0

theorem eval_x (v : Values) {i : ℕ} (hi : i < 17) : (X i).eval v = v.x i := by
  rw [X,dif_pos hi]

theorem eval_aux (v : Values) {i : ℕ} (hi : i < 7) : (A i).eval v = v.aux i := by
  rw [A,dif_pos hi]

def residual (scale target r : ℕ) (proofSum : Quad) : Quad :=
  (10000*scale) • A 0 - (target*scale+406*r) • (X 0 * X 0) - proofSum

theorem check_residual {v : Values} (bounded : v.Bounded) {scale target r : ℕ}
    {proofSum : Quad} (non : 0 ≤ proofSum.eval v) (pos : 0 < scale)
    (ok : (residual scale target r proofSum).code.check width 406 r = true) :
    (target : ℝ) * (v.x 0 * v.x 0) ≤ 10000 * v.aux 0 := by
  have h := ((residual scale target r proofSum).valid v).lower ok (Values.bounds bounded)
  simp only [residual,Form.eval_sub,Form.eval_scale,eval_product,eval_x v (by decide : 0 < 17),
    eval_aux v (by decide : 0 < 7)] at h
  push_cast at h
  apply le_of_mul_le_mul_left _ (show 0 < (scale : ℝ) by exact_mod_cast pos)
  linarith only [h,non]

end
end Erdos917.Slots
