import Erdos917.CentralBase

/-!
# Pricing the three matchings with the relaxed common-neighbor bound
-/

namespace Erdos917.Slots.Expanded
noncomputable section

def relaxedLine (i : ℕ) : Lin :=
  401 • X 0 - 500 • (X 4 + sizeAt i + X 1)

def centralMatching (τ : ℕ) (p : RefinedPrices) : Rows where
  lines := (centralBase p.old p.shared).lines ++
    [1000 • (X 2+X 3)-τ • X 0,relaxedLine 0,relaxedLine 1,relaxedLine 2]
  bounds := (centralBase p.old p.shared).bounds ++
    matchingRows 0 1 p.pairs p.incidences ++ matchingRows 1 0 p.pairs p.incidences ++
    matchingRows 2 0 p.pairs p.incidences ++ p.exterior.flatMap (fun k => rateOutsideRowsAt τ k.1 k.2)

end
end Erdos917.Slots.Expanded

namespace Erdos917.Accounts
open SimpleGraph Slots Slots.Expanded
open scoped Classical

variable {τ : ℕ} {t : Data} {x y z : Loss} {w L R : ℝ}

theorem CentralSplit.matching_valid (c : CentralSplit τ t x y z w L R) (p : RefinedPrices) :
    (centralMatching τ p).Valid (t.expanded x y z) := by
  have h := c.old
  have base := c.base_valid p.old p.shared
  constructor
  · simp only [centralMatching,List.forall_mem_append]
    refine ⟨base.1,?_⟩
    simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true,
      relaxedLine,Form.eval_sub,Form.eval_add,Form.eval_scale,t.low,t.X0,t.X1,t.X2,t.X3,t.X4,
      h.first.size,h.second.size,h.third.size]
    push_cast
    exact ⟨by linarith only [c.gap],by linarith only [c.first],
      by linarith only [c.second],by linarith only [c.third]⟩
  simp only [centralMatching,List.forall_mem_append]
  refine ⟨⟨⟨⟨base.2,h.viewA.matching_rows h.second c.pairs.a c.localPrice.first _ _⟩,
    h.viewB.matching_rows h.first c.pairs.b c.localPrice.second _ _⟩,
    h.viewD.matching_rows h.first c.pairs.d c.localPrice.third _ _⟩,?_⟩
  intro r hr
  obtain ⟨⟨k,j⟩,_,mem⟩ := List.mem_flatMap.mp hr
  exact c.outside_rows k j r mem

end Erdos917.Accounts
