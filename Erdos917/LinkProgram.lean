import Erdos917.LinkedTriangle
import Erdos917.RefinedProgram

/-!
# Integer forms for the joint private-link estimates
-/

namespace Erdos917.Slots.Expanded
noncomputable section

def privateForm (i j b k : ℕ) : Wide :=
  let f := radius i-coverAt i
  let line := X 1+(1+k) • f
  40000 • (widen (A 0-X 0*X 1-radius i*(costAt i-X 1)-f*(costAt b-X 1)) +
    k • remainder i j) + 4 • widen (X 0*X 0) +
    10000 • widen (line*line) -
    (10000*(1+k)) • widen (4 • (f*(X 0+radius i-costAt i-costAt b))+f*f)

def twoBills (b : Wide) (m : ℕ) : List Wide :=
  [b + m • remainingService,b + m • remainingReach]

def privateForms (i j b : ℕ) (ks : List ℕ) : List Wide :=
  ks.flatMap fun k => twoBills (privateForm i j b k) (40000*k)

end
end Erdos917.Slots.Expanded

namespace Erdos917.Accounts
open Slots Slots.Expanded

variable {t : Data} {x y z : Loss} {w L R : ℝ}

theorem Reserved.both_bills (h : Reserved t x y z w) (b : Wide) (m : ℕ)
    (pay : 0 ≤ b.eval (t.expanded x y z) + m*(t.left-w)) :
    ∀ r ∈ twoBills b m, 0 ≤ r.eval (t.expanded x y z) := by
  simp only [twoBills,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,
    and_true,Form.eval_add,Form.eval_scale]
  have pos : 0 ≤ (m : ℝ) := Nat.cast_nonneg _
  exact ⟨pay.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left h.service_rest pos)),
    pay.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left h.reach_rest pos))⟩

set_option maxHeartbeats 1100000 in
theorem ExtraView.private_form {i j b : ℕ} {s d t' : Side} {l : Loss} {p q f g u v : ℝ}
    (a : ExtraView (t.expanded x y z) t i s l p q) (c : View t j d f g) (h : View t b t' u v)
    (bound : s.privateLimit t.n t.sum t.a.c t'.c d.c t.C (t.left-w))
    (k : ℕ) (small : k ≤ 64) :
    0 ≤ (privateForm i j b k).eval (t.expanded x y z) +
      (↑(40000*k : ℕ) : ℝ)*(t.left-w) := by
  have pay := bound k (Nat.cast_nonneg _) (by exact_mod_cast small)
  have C : (A 0).eval t.values = t.C := rfl
  simp only [privateForm,Form.eval_scale,Form.eval_add,Form.eval_sub,eval_widen,t.low,
    eval_product,a.rad,a.cover,a.cost,h.cost,t.X0,t.X1,C,a.remainder_eq c]
  push_cast
  linarith only [pay]

theorem ExtraView.private_forms {i j b : ℕ} {s d t' : Side} {l : Loss} {p q f g u v : ℝ}
    (a : ExtraView (t.expanded x y z) t i s l p q) (c : View t j d f g) (h : View t b t' u v)
    (old : Reserved t x y z w) (bound : s.privateLimit t.n t.sum t.a.c t'.c d.c t.C (t.left-w))
    {ks : List ℕ} (small : ∀ k ∈ ks, k ≤ 64) :
    ∀ r ∈ privateForms i j b ks, 0 ≤ r.eval (t.expanded x y z) := by
  intro r hr
  obtain ⟨k,hk,mem⟩ := List.mem_flatMap.mp hr
  exact old.both_bills _ _ (a.private_form c h bound k (small k hk)) r mem

end Erdos917.Accounts