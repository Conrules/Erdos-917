import Erdos917.CheckedForms

/-!
# A checkable certificate at a leaf

There are three kinds of nonnegative contributions. They are
nonnegative multiples of the supplied quadratic bounds, products
of two nonnegative linear forms, and squares of signed linear
forms. An out-of-range row index contributes zero.
-/

namespace Erdos917.Slots
noncomputable section

def vectorAt : ℕ → List ℤ → Lin
  | _, [] => 0
  | i, z :: zs =>
    (if z < 0 then -(z.natAbs • X i) else z.natAbs • X i) + vectorAt (i+1) zs

def vector (xs : List ℤ) := vectorAt 0 xs

structure Rows where
  lines : List Lin
  bounds : List Quad

def Rows.Valid (s : Rows) (v : Values) : Prop :=
  (∀ p ∈ s.lines, 0 ≤ p.eval v) ∧ (∀ p ∈ s.bounds, 0 ≤ p.eval v)

def Rows.extend (s : Rows) (p : Lin) (q : Quad) : Rows := ⟨p :: s.lines,q :: s.bounds⟩

theorem Rows.Valid.extend {v : Values} {s : Rows} (h : s.Valid v) {p : Lin} {q : Quad}
    (hp : 0 ≤ p.eval v) (hq : 0 ≤ q.eval v) : (s.extend p q).Valid v := by
  simpa only [Rows.Valid,Rows.extend,List.forall_mem_cons] using And.intro (And.intro hp h.1)
    (And.intro hq h.2)

def combination {T : Type} (term : T → Quad) : List T → Quad
  | [] => 0
  | t :: ts => term t + combination term ts

theorem combination_nonneg {T : Type} {v : Values} {term : T → Quad}
    (h : ∀ t, 0 ≤ (term t).eval v) (ts : List T) : 0 ≤ (combination term ts).eval v := by
  induction ts with
  | nil => simp [combination]
  | cons t ts ih => exact add_nonneg (h _) ih

structure Packet where
  direct : List (ℕ × ℕ)
  pairs : List (ℕ × ℕ × ℕ)
  squares : List (List ℤ)

def Packet.total (p : Packet) (s : Rows) : Quad :=
  combination (fun t => t.2 • s.bounds.getD t.1 0) p.direct +
    combination (fun t => t.2.2 • (s.lines.getD t.1 0 * s.lines.getD t.2.1 0)) p.pairs +
    combination (fun a => vector a * vector a) p.squares

theorem at_nonneg {v : Values} {n : ℕ} {tag : ℕ → ℕ} {vars : Values → ℕ → ℝ}
    {ps : List (Form n tag vars)} (h : ∀ p ∈ ps, 0 ≤ p.eval v) (i : ℕ) :
    0 ≤ (ps.getD i 0).eval v := by
  rw [List.getD_eq_getElem?_getD]
  cases eq : ps[i]? with
  | none => exact le_rfl
  | some p => exact h p (List.mem_of_getElem? eq)

theorem Packet.total_nonneg {v : Values} {s : Rows} (h : s.Valid v) (p : Packet) :
    0 ≤ (p.total s).eval v := by
  unfold total
  simp only [Form.eval_add]
  refine add_nonneg (add_nonneg (combination_nonneg ?_ _) (combination_nonneg ?_ _))
    (combination_nonneg ?_ _)
  · intro t
    exact mul_nonneg (Nat.cast_nonneg _) (at_nonneg h.2 _)
  · intro t
    exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (at_nonneg h.1 _) (at_nonneg h.1 _))
  intro t
  exact mul_self_nonneg _

def Packet.ok (s : Rows) (target scale r : ℕ) (p : Packet) : Bool :=
  (residual scale target r (p.total s)).code.check width 406 r

theorem Packet.bound {s : Rows} {target scale r : ℕ} {p : Packet} {v : Values}
    (ok : p.ok s target scale r = true) (pos : 0 < scale) (b : v.Bounded) (h : s.Valid v) :
    (target : ℝ) * (v.x 0 * v.x 0) ≤ 10000 * v.aux 0 :=
  check_residual b (p.total_nonneg h) pos ok

end
end Erdos917.Slots
