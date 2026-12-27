import Erdos917.ChosenData
import Erdos917.ChosenRows

/-!
# Evaluating the price and the separate shore inequalities
-/

namespace Erdos917.Accounts
open Slots

variable {t : Data} {i j k l : ℕ} {s r : Side} {p q w z other P : ℝ}

theorem Chosen.first (h : Chosen t P) : View t 0 t.a t.ab t.da :=
  make_view h.a.toGood rfl rfl rfl rfl rfl rfl rfl rfl

theorem Chosen.second (h : Chosen t P) : View t 1 t.b t.bd t.ab :=
  make_view h.b.toGood rfl rfl rfl rfl rfl rfl rfl rfl

theorem Chosen.third (h : Chosen t P) : View t 2 t.d t.da t.bd := by
  refine make_view h.d.toGood rfl ?_ rfl rfl rfl rfl rfl rfl
  change t.sum+t.u-t.n-(2:ℕ)*t.z-(t.a.o-t.z)-(t.b.o-t.z) = t.d.o-t.z
  push_cast
  linarith only [h.overlap]

theorem Chosen.payable (h : Chosen t P) : Payable t.values := by
  intro i hi
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
  · exact h.first.ratio h.a.toGood
  · exact h.second.ratio h.b.toGood
  exact h.third.ratio h.d.toGood

theorem Data.selected_price (t : Data) (k : ℕ) :
    (Selected.price k).eval t.values = 1000*(t.sum - (k : ℝ)/1000*t.n) := by
  rw [Selected.price,Form.eval_sub,Form.eval_scale,Form.eval_scale,t.total,t.X0]
  push_cast
  ring

theorem View.chosen_lines (v : View t i s p q)
    (h : ChosenSide s t.n t.sum t.u t.z p q other P) (eq : P = t.sum - (k : ℝ)/1000*t.n) :
    ∀ a ∈ Selected.sideLines k i, 0 ≤ a.eval t.values := by
  simp only [Selected.sideLines,List.forall_mem_append]
  refine ⟨v.lines h.toGood,?_⟩
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true,
    Form.eval_sub,Form.eval_scale,Form.eval_add,t.X0,t.X4,v.size,t.selected_price,← eq]
  push_cast
  linarith only [h.common]

theorem View.chosen_rows (v : View t i s p q) (a : View t j r w z)
    (h : ChosenSide s t.n t.sum t.u t.z p q other P) (cross : Cross s r t.n p)
    (eq : (costAt l).eval t.values = other) (slopes : List ℕ) :
    ∀ b ∈ Selected.sideRows slopes i j l, 0 ≤ b.eval t.values := by
  have dem : (need i).eval t.values = s.demand t.u p q := by
    simp only [need,Form.eval_sub,Form.eval_add,eval_product,v.size,v.cost,v.out,v.back,
      v.off,v.cover,t.X4,Side.demand]
  have rest : (Selected.surplus i l).eval t.values = s.D-s.m*(2*t.n-t.sum-s.c-other) := by
    simp only [Selected.surplus,Form.eval_sub,Form.eval_scale,eval_product,v.extra,
      v.cover,v.cost,t.X0,t.total,eq]
    push_cast
    rfl
  simp only [Selected.sideRows,List.forall_mem_append]
  refine ⟨⟨v.bounds a h.toGood cross,?_⟩,?_⟩
  · simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true,
      Form.eval_sub,Form.eval_add,Form.eval_scale,eval_product,v.extra,v.cost,v.size,v.cover,
      v.off,rest,dem]
    push_cast
    exact ⟨h.mark,by linarith only [h.joint],by linarith only [h.upper]⟩
  intro b hb
  obtain ⟨R,_,rfl⟩ := List.mem_map.mp hb
  simp only [Selected.observer,Form.eval_sub,Form.eval_add,Form.eval_scale,eval_product,
    v.extra,v.cost,v.size,v.cover,rest,dem]
  push_cast
  linarith only [h.unmatched R (Nat.cast_nonneg _)]

end Erdos917.Accounts
