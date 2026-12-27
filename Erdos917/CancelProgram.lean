import Erdos917.CancelSide
import Erdos917.ChosenProgram

/-!
# A quadratic program with the arc count cancelled

The slopes used in the incident estimates are natural numbers.
The signs are verified over the reals after evaluating each row.
-/

namespace Erdos917.Slots.Selected
noncomputable section

def cancel (i l : ℕ) (param : ℕ × ℕ) : Quad :=
  let r := param.1
  let v := param.2
  let m := coverAt i
  let d := costAt i-sizeAt i
  let L := surplus i l
  let z := 2 • ((r+2) • m + d) - (7 • costAt l - 2 • X 0 - 4 • X 5)
  (8*r*v) • (2 • (m*m+excess i-need i) + 7 • L) +
    (1+v) • (v • (z*z) + 4 • (d*d + 4 • L))

def corrected (k : ℕ) (slopes : List ℕ) (terms : List (ℕ × ℕ)) : Rows :=
  let base := initial k slopes
  let added := base.bounds ++ terms.map (cancel 0 1) ++
    terms.map (cancel 1 0) ++ terms.map (cancel 2 0)
  { base with bounds := added }

end
end Erdos917.Slots.Selected

namespace Erdos917.Accounts
open Slots
variable {t : Data} {i l k : ℕ} {s : Side} {p q other P : ℝ}

theorem View.cancel_eval (a : View t i s p q) (h : CancelSide s t.n t.sum t.z t.u p q other)
    (eq : (costAt l).eval t.values = other) (terms : List (ℕ × ℕ)) :
    ∀ b ∈ terms.map (Selected.cancel i l), 0 ≤ b.eval t.values := by
  have dem : (need i).eval t.values = s.demand t.u p q := by
    simp only [need,Form.eval_sub,Form.eval_add,eval_product,a.size,a.cost,a.out,a.back,
      a.off,a.cover,t.X4,Side.demand]
  have rest : (Selected.surplus i l).eval t.values = s.D-s.m*(2*t.n-t.sum-s.c-other) := by
    simp only [Selected.surplus,Form.eval_sub,Form.eval_scale,eval_product,a.extra,
      a.cover,a.cost,t.X0,t.total,eq]
    push_cast
    rfl
  intro b hb
  obtain ⟨⟨r,v⟩,_,rfl⟩ := List.mem_map.mp hb
  simp only [Selected.cancel,Form.eval_sub,Form.eval_add,Form.eval_scale,eval_product,
    a.extra,a.cost,a.size,a.cover,rest,dem,eq,t.X0,t.X5]
  push_cast
  have bound := h r v (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  unfold Side.gap at bound
  linarith only [bound]

theorem CancelSet.rows (h : CancelSet t) (base : Chosen t P)
    (eq : P = t.sum-(k : ℝ)/1000*t.n) (slopes : List ℕ) (terms : List (ℕ × ℕ)) :
    (Selected.corrected k slopes terms).Valid t.values := by
  obtain ⟨ln,bd⟩ := base.rows eq slopes
  refine ⟨ln,?_⟩
  simp only [Selected.corrected,List.forall_mem_append]
  exact ⟨⟨⟨bd,base.first.cancel_eval h.first base.second.cost terms⟩,
    base.second.cancel_eval h.second base.first.cost terms⟩,
    base.third.cancel_eval h.third base.first.cost terms⟩

end Erdos917.Accounts