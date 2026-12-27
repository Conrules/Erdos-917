import Erdos917.ChosenViews

/-!
# From real minimum-triangle estimates to the integer program
-/

namespace Erdos917.Accounts
open Slots

variable {t : Data} {k : ℕ} {P : ℝ}

theorem Chosen.part_sizes (h : Chosen t P) :
    t.n-(t.a.y+t.b.y+t.d.y)-t.u = (t.sum+t.u-t.n)-t.z := by
  have add : t.sum = t.a.c+t.b.c+t.d.c := rfl
  linarith only [h.overlap,h.a.count,h.b.count,h.d.count,add]

theorem Chosen.room (h : Chosen t P) (eq : P = t.sum - (k : ℝ)/1000*t.n) :
    (Selected.room k).eval t.values = 1000*t.spare P := by
  have C : (A 0).eval t.values = t.C := rfl
  simp only [Selected.room,Form.eval_sub,Form.eval_add,Form.eval_scale,eval_product,C,
    t.selected_price,← eq,t.X1,t.X2,t.X3,t.X4,t.X5,t.weight,h.first.size,h.second.size,
    h.third.size,h.first.extra,h.second.extra,h.third.extra,Data.spare]
  push_cast
  rw [← h.part_sizes]
  ring

theorem Chosen.rows (h : Chosen t P) (eq : P = t.sum - (k : ℝ)/1000*t.n)
    (slopes : List ℕ) : (Selected.initial k slopes).Valid t.values := by
  have fa := h.first
  have fb := h.second
  have fc := h.third
  constructor
  · simp only [Selected.initial,List.forall_mem_append]
    refine ⟨⟨⟨?_,fa.chosen_lines h.a eq⟩,fb.chosen_lines h.b eq⟩,fc.chosen_lines h.d eq⟩
    simp only [and_true,List.forall_mem_cons,List.not_mem_nil,false_implies,
      implies_true,Form.eval_sub,Form.eval_scale,t.X0,t.X1,t.X2,t.X3,t.X4,t.X5,
      t.selected_price,← eq]
    push_cast
    exact ⟨h.u0.trans h.un,by linarith only [h.floor],sub_nonneg.mpr h.ab,sub_nonneg.mpr h.bd,
      h.u0,h.z0⟩
  have ha := fa.chosen_rows fb h.a h.abPair fb.cost slopes
  have hb := fb.chosen_rows fc h.b h.bdPair fa.cost slopes
  have hd := fc.chosen_rows fa h.d h.daPair fa.cost slopes
  simp only [Selected.initial,List.forall_mem_append]
  refine ⟨⟨⟨?_,ha⟩,hb⟩,hd⟩
  simp only [and_true,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,
    h.room eq,Form.eval_sub,Form.eval_add,Form.eval_scale,eval_product,t.X0,t.X3,t.X4,
    t.X5,t.weight,t.total,fa.cover,fb.cover,fc.cover,fa.off,fb.off,fc.off]
  push_cast
  exact ⟨by linarith only [h.available],by linarith only [h.chain],by linarith only [h.inactive],
    by linarith only [h.service]⟩

end Erdos917.Accounts
