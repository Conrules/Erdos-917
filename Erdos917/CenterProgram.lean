import Erdos917.CenterRows

/-!
# Paying for the three classes from the same reserve
-/

namespace Erdos917.Accounts
open Slots

variable {t : Data} {A B C P : ℝ} {k : ℕ}

theorem CenterData.rows (h : CenterData t P A B C)
    (base : Chosen t P) (cancel : CancelSet t)
    (eq : P = t.sum-(k : ℝ)/1000*t.n) (slopes : List ℕ) (terms : List (ℕ × ℕ))
    (choices : List (ℕ × ℕ × ℕ)) :
    (Selected.centerSystem k slopes terms choices).Valid t.values := by
  obtain ⟨ln,bd⟩ := cancel.rows base eq slopes terms
  refine ⟨ln,?_⟩
  simp only [Selected.centerSystem,List.forall_mem_append]
  refine ⟨bd,?_⟩
  intro r hr
  obtain ⟨⟨i,j,l⟩,_,mem⟩ := List.mem_flatMap.mp hr
  have a := base.first
  have b := base.second
  have c := base.third
  have x := a.center_eval b c eq b.cost a.cost a.cost h.first i
  have y := b.center_eval c a eq a.cost a.cost b.cost h.second j
  have z := c.center_eval a b eq a.cost b.cost a.cost h.third l
  simp only [Selected.centerRows,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl <;>
    simp only [Form.eval_add,Form.eval_scale,base.room eq,base.reach eq,base.supply eq] <;>
    push_cast
  · linarith only [x,y,z,h.cost.base]
  · linarith only [x,y,z,h.cost.inactive]
  linarith only [x,y,z,h.cost.service]

end Erdos917.Accounts