import Erdos917.VariationCompare
import Erdos917.ChargeExceptions

/-!
# Separating the triangle terms in the two variations
-/

namespace Erdos917.Variation
open Finset SimpleGraph
open scoped Classical

noncomputable section

open Charge

variable {V I : Type*} [Fintype V] {F : Network V I} {d : Rates} {x y z : V}
  {S U W : Finset V} {w g : V → ℝ} {a r q : ℝ}

def hot (F : Network V I) (x y z : V) : Prop :=
  F.graph.Adj x y ∧ z ∈ F.seeds x ∧ z ∈ F.inside y

def triple (p : V → V → V → Prop) (w : V → ℝ) (x y z : V) : ℝ :=
  if p x y z then w x*w y*w z else 0

def total (p : V → V → V → Prop) (w : V → ℝ) : ℝ :=
  ∑ x, ∑ y, ∑ z, triple p w x y z

omit [Fintype V] in
theorem triple_nn (p : V → V → V → Prop) (non : ∀ v, 0 ≤ w v) (x y z : V) :
    0 ≤ triple p w x y z := by
  unfold triple
  split
  · exact mul_nonneg (mul_nonneg (non _) (non _)) (non _)
  exact le_rfl

theorem total_nn (p : V → V → V → Prop) (non : ∀ v, 0 ≤ w v) : 0 ≤ total p w :=
  sum_nonneg fun x _ => sum_nonneg fun y _ => sum_nonneg fun z _ => triple_nn p non x y z

theorem mixed_upper (F : Network V I) (non : ∀ v, 0 ≤ w v) (cap : ∀ v, w v ≤ q) :
    total F.mixed w ≤ q^3*F.exceptions := by
  unfold total Network.exceptions
  simp only [mul_sum]
  refine sum_le_sum fun x _ => sum_le_sum fun y _ => sum_le_sum fun z _ => ?_
  unfold triple
  split
  · rw [mul_one,pow_succ,sq]
    have pos := (non x).trans (cap x)
    exact mul_le_mul (mul_le_mul (cap x) (cap y) (non y) pos) (cap z) (non z)
      (mul_nonneg pos pos)
  simp

theorem rotate (p : V → V → V → Prop) (w : V → ℝ) :
    (∑ z, ∑ x, ∑ y, triple p w x y z) = total p w := by
  unfold total
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

theorem two_seeds (xy : F.graph.Adj x y) (xz : z ∈ F.seeds x) (yz : z ∈ F.seeds y) :
    F.mixed x y z := by
  obtain ⟨a,b,c⟩ := in_seeds.mp xz
  obtain ⟨d,e,_⟩ := in_seeds.mp yz
  refine ⟨xy,a,d,?_⟩
  intro h
  have u := h.1.trans c
  rcases F.ends x y xy with i|i
  · exact b (u.symm.trans i)
  exact e (u.symm.trans i)

theorem hot_cost (h : hot F x y z) (d : Rates) :
    F.unitCost d x y = 1/d.t := by
  obtain ⟨e,u,v⟩ := h
  have a := (in_seeds.mp u).2.1
  have b := (in_inside.mp v).2
  rw [Network.unitCost,if_pos e,if_neg (fun q => a (b.trans q.symm))]

theorem ordinary_triangle (xy : F.graph.Adj x y) (xz : F.graph.Adj x z)
    (yz : F.graph.Adj y z) (yout : F.tag y ≠ F.tag x) (zout : F.tag z ≠ F.tag x) :
    hot F x y z ∨ F.mixed x y z := by
  rcases second_mixed (show x ∈ F.part (F.tag x) from in_part.mpr rfl)
    (in_away.mpr yout) (in_away.mpr zout) xy xz yz with h|h
  · exact Or.inl ⟨xy,mem_inter.mp h⟩
  exact Or.inr h

end

end Erdos917.Variation
