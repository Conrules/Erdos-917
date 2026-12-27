import Erdos917.WideForms
import Erdos917.ShoreProgram

/-!
# Checkable branches with a separate arc coordinate

The linear tests use the original coordinates. The new ratio
rule charges the sum of excess and retained internal arcs.
-/

namespace Erdos917.Slots.Expanded
noncomputable section

structure Rows where
  lines : List Lin
  bounds : List Wide

def Rows.Valid (s : Rows) (v : Values) : Prop :=
  (∀ p ∈ s.lines, 0 ≤ p.eval v.low) ∧ (∀ p ∈ s.bounds, 0 ≤ p.eval v)

def Rows.extend (s : Rows) (p : Lin) (q : Wide) : Rows := ⟨p :: s.lines,q :: s.bounds⟩

theorem Rows.Valid.extend {v : Values} {s : Rows} (h : s.Valid v) {p : Lin} {q : Wide}
    (hp : 0 ≤ p.eval v.low) (hq : 0 ≤ q.eval v) : (s.extend p q).Valid v := by
  simpa only [Rows.Valid,Rows.extend,List.forall_mem_cons] using And.intro (And.intro hp h.1)
    (And.intro hq h.2)

def combination {T : Type} (term : T → Wide) : List T → Wide
  | [] => 0
  | t :: ts => term t + combination term ts

theorem combination_nonneg {T : Type} {v : Values} {term : T → Wide}
    (h : ∀ t, 0 ≤ (term t).eval v) (ts : List T) : 0 ≤ (combination term ts).eval v := by
  induction ts with
  | nil => simp [combination]
  | cons t ts ih => exact add_nonneg (h _) ih

def total (p : Packet) (s : Rows) : Wide :=
  combination (fun t => t.2 • s.bounds.getD t.1 0) p.direct +
    combination (fun t => t.2.2 • widen (s.lines.getD t.1 0 * s.lines.getD t.2.1 0)) p.pairs +
    combination (fun a => widen (vector a * vector a)) p.squares

theorem total_nonneg {v : Values} {s : Rows} (h : s.Valid v) (p : Packet) :
    0 ≤ (total p s).eval v := by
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

def ok (s : Rows) (target scale r : ℕ) (p : Packet) : Bool :=
  (wideResidual scale target r (total p s)).code.check width 415 r

theorem bound {s : Rows} {target scale r : ℕ} {p : Packet} {v : Values}
    (ok : ok s target scale r p = true) (pos : 0 < scale) (b : v.WideBounded) (h : s.Valid v) :
    (target : ℝ) * (v.x 0 * v.x 0) ≤ 10000 * v.aux 0 :=
  wide_residual_bound b (total_nonneg h p) pos ok

def due (i p q : ℕ) : Wide :=
  q • widen (excess i) - p • (widen (excess i) + aux16 (7+i))

def Payable (v : Values) : Prop := ∀ i < 3, ∀ p q : ℕ, 0 < p → 3*p < 2*q →
  0 ≤ (threshold i p q).eval v.low → 0 ≤ (due i p q).eval v

def added : Cut → Wide
  | .ratio i p q => if i < 3 ∧ 0 < p ∧ 3*p < 2*q then due i p q else 0
  | .plane _ => 0

theorem sufficient {v : Values} (pay : Payable v) (c : Cut)
    (h : 0 ≤ c.test.eval v.low) : 0 ≤ (added c).eval v := by
  cases c with
  | plane _ => exact le_rfl
  | ratio i p q =>
    rw [added]
    split
    · next ok => exact pay i ok.1 p q ok.2.1 ok.2.2 h
    exact le_rfl

def yes (s : Rows) (c : Cut) : Rows := s.extend c.test (added c)
def no (s : Rows) (c : Cut) : Rows := s.extend (-c.test) 0

def Proves (s : Rows) (target : ℕ) : Prop :=
  ∀ v : Values, v.WideBounded → Payable v → s.Valid v →
    (target : ℝ) * (v.x 0 * v.x 0) ≤ 10000 * v.aux 0

theorem split_at {s : Rows} {target : ℕ} (c : Cut)
    (yes : Proves (yes s c) target) (no : Proves (no s c) target) : Proves s target := by
  intro v b hp h
  rcases le_total 0 (c.test.eval v.low) with l | r
  · exact yes v b hp (h.extend l (sufficient hp c l))
  exact no v b hp (h.extend (neg_nonneg.mpr r) le_rfl)

theorem leaf {target : ℕ} {s : Rows} (p : Packet) (r : ℕ)
    (ok : ok s target (10^20) r p = true) : Proves s target :=
  fun _ b _ h => bound ok (by decide) b h

end
end Erdos917.Slots.Expanded
