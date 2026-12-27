import Erdos917.SplitProgram

/-!
# A common system for the incidence and exterior inequalities

A certificate uses only the old coordinates. The two separate
exterior bills disappear before the certificate is evaluated.
-/

namespace Erdos917.Slots.Expanded
noncomputable section

structure RefinedPrices where
  old : Prices
  shared : List ℕ
  pairs : List (ℕ × ℕ)
  incidences : List (ℕ × ℕ × ℕ)
  exterior : List (ℕ × ℕ)

def commonLine (i : ℕ) : Lin :=
  4 • X 0 - 5 • (X 4 + sizeAt i + X 1)

def refined (p : RefinedPrices) : Rows where
  lines := (paired p.old p.shared []).lines ++
    [500 • (X 2+X 3)-379 • X 0,commonLine 0,commonLine 1,commonLine 2]
  bounds := (paired p.old p.shared []).bounds ++
    matchingRows 0 1 p.pairs p.incidences ++ matchingRows 1 0 p.pairs p.incidences ++
    matchingRows 2 0 p.pairs p.incidences ++ p.exterior.flatMap (fun k => outsideRowsAt k.1 k.2)

end
end Erdos917.Slots.Expanded

namespace Erdos917.Accounts
open SimpleGraph Slots Slots.Expanded
open scoped Classical

variable {t : Data} {x y z : Loss} {w L R : ℝ}

theorem Refined.valid (c : Refined t x y z w L R) (p : RefinedPrices) :
    (refined p).Valid (t.expanded x y z) := by
  have h := c.old
  have base := h.paired_valid c.joint c.fan c.chain c.left c.dual p.old p.shared []
  constructor
  · simp only [refined,List.forall_mem_append]
    refine ⟨base.1,?_⟩
    simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true,
      commonLine,Form.eval_sub,Form.eval_add,Form.eval_scale,t.low,t.X0,t.X1,t.X2,t.X3,t.X4,
      h.first.size,h.second.size,h.third.size]
    push_cast
    exact ⟨by linarith only [c.gap],by linarith only [c.first],
      by linarith only [c.second],by linarith only [c.third]⟩
  simp only [refined,List.forall_mem_append]
  refine ⟨⟨⟨⟨base.2,h.viewA.matching_rows h.second c.pairs.a c.localPrice.first _ _⟩,
    h.viewB.matching_rows h.first c.pairs.b c.localPrice.second _ _⟩,
    h.viewD.matching_rows h.first c.pairs.d c.localPrice.third _ _⟩,?_⟩
  intro r hr
  obtain ⟨⟨k,j⟩,_,mem⟩ := List.mem_flatMap.mp hr
  exact c.outside_rows k j r mem

theorem Refined.bound {p : RefinedPrices} {k : ℕ} (c : Refined t x y z w L R)
    (proof : Expanded.Proves (refined p) k) :
    (k : ℝ)*(t.n*t.n) ≤ 10000*t.C :=
  proof _ c.old.bounded_all c.old.payable_all (c.valid p)

universe u

theorem refined_program_cost {prices : RefinedPrices} {k : ℕ} {D : ℝ}
    (proof : Expanded.Proves (refined prices) k)
    (lo : 0.3 ≤ D) (hi : D ≤ 0.3949) (coef : 10000*D ≤ (k : ℝ)) :
    ScreenedTriangleCost.{u} D := by
  intro V _ G F a b c h crit scr big
  rcases lt_or_ge (totalCost F 4) (0.3949*(Fintype.card V : ℝ)^2) with low | enough
  · obtain ⟨t,x,y,z,w,L,R,ok,n,C⟩ := refined_triangle h crit scr big low
    have bound := (mul_le_mul_of_nonneg_right coef (mul_self_nonneg t.n)).trans (ok.bound proof)
    rw [n,C] at bound
    have low' : totalCost F 4 < 0.398*(Fintype.card V : ℝ)^2 := by
      linarith only [low,sq_nonneg (Fintype.card V : ℝ)]
    have pos : 0 < (Fintype.card V : ℝ) := by linarith only [big]
    linarith only [bound,h.last_bound low',pos,lo,mul_le_mul_of_nonneg_right lo pos.le]
  exact (mul_le_mul_of_nonneg_right hi (sq_nonneg _)).trans enough

end Erdos917.Accounts
