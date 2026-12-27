import Erdos917.ReserveData

/-!
# Simultaneous realization with the common excess reserved

The same quantity w is used in every comparison. In the graph
realization it is exactly the sum over common neighbors of the
amount by which their costs exceed the third greedy minimum.
-/

namespace Erdos917.Accounts
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {a b c : V}

theorem data_left (F : SimpleGraph V) (a b c : V)
    (m₁ b₁ q₁ m₂ b₂ q₂ m₃ b₃ q₃ : ℕ) :
    (graphData F a b c m₁ b₁ q₁ m₂ b₂ q₂ m₃ b₃ q₃).left =
      exteriorFree F a b c + extraCost F (common3 F a b c) (cost F 4 c) := by
  simp only [Data.left,Data.base,graphData,side,exteriorFree,greedyFree,shoreExtra]
  rw [shore_swap F b c a]
  ring

theorem reserved_of_shores (h : GreedyTriangle F a b c) (crit : EdgeCritical G 5)
    (scr : Screened G F) (big : 60 ≤ (Fintype.card V : ℝ))
    (low : totalCost F 4 < 0.3949*(Fintype.card V : ℝ)^2)
    {m₁ b₁ q₁ m₂ b₂ q₂ m₃ b₃ q₃ : ℕ}
    (u₁ : ShoreData G F a (shore F a b c) m₁ b₁ q₁)
    (u₂ : ShoreData G F b (shore F b c a) m₂ b₂ q₂)
    (u₃ : ShoreData G F c (shore F c a b) m₃ b₃ q₃) :
    Reserved (graphData F a b c m₁ b₁ q₁ m₂ b₂ q₂ m₃ b₃ q₃)
      (losses G F a b c m₁ q₁) (losses G F b c a m₂ q₂) (losses G F c a b m₃ q₃)
      (extraCost F (common3 F a b c) (cost F 4 c)) := by
  have low' : totalCost F 4 < 0.398*(Fintype.card V : ℝ)^2 := by
    linarith only [low,sq_nonneg (Fintype.card V : ℝ)]
  have prices := fun z hz => h.toAnchorTriple.loss_totals crit scr.toCoupled scr.le m₁ q₁ m₂ q₂ m₃ q₃
    (z := z) hz
  have first := reserve_cost (r := cost F 4 c) F fun z hz => (prices z hz).1
  have second := reserve_cost (r := cost F 4 c) F fun z hz => (prices z hz).2
  refine ⟨combined_of_shores h crit scr.toCoupled scr.le low' u₁ u₂ u₃,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · apply sum_nonneg
    intro x hx
    obtain ⟨ax,bx,_⟩ := mem_common3.mp hx
    exact sub_nonneg.mpr (h.third _ (by simp [ax,bx]))
  · have pay := reserve_cost (r := cost F 4 c) (A := common3 F a b c)
      (s := (5*(Fintype.card V+2 : ℝ)-((missesThree F a b c).card+5 : ℝ))/3 -
        (cost F 4 a+cost F 4 b+cost F 4 c)) F (by
        intro z hz
        obtain ⟨az,bz,cz⟩ := mem_common3.mp hz
        linarith only [h.toAnchorTriple.shifted_four crit scr.toCoupled scr.le az bz cz])
    simp only [Data.sum,graphData,side]
    linarith only [pay]
  · simp only [Data.sum,graphData,side]
    apply reserve_cost
    intro z hz
    obtain ⟨az,bz,cz⟩ := mem_common3.mp hz
    linarith only [marked_cost crit scr.toCoupled scr.le h.ab h.ac h.bc az bz (scr.le cz)]
  · simp only [graphData,side,losses]
    rw [common3_rotate F b c a,common3_rotate F a b c]
    linarith only [first]
  · simp only [Data.sum,graphData,side,losses]
    rw [common3_rotate F b c a,common3_rotate F a b c]
    linarith only [second]
  · rw [data_left]
    simp only [Side.batch,Side.targets,graphData,side]
    linarith only [u₁.reserved h crit scr big low h.chargeA]
  · rw [data_left]
    simp only [Side.batch,Side.targets,graphData,side]
    linarith only [u₂.reserved h crit scr big low h.chargeB]
  rw [data_left]
  simp only [Side.batch,Side.targets,graphData,side]
  linarith only [u₃.reserved h crit scr big low h.chargeD]

theorem reserved_triangle (h : GreedyTriangle F a b c) (crit : EdgeCritical G 5)
    (scr : Screened G F) (big : 60 ≤ (Fintype.card V : ℝ))
    (low : totalCost F 4 < 0.3949*(Fintype.card V : ℝ)^2) :
    ∃ (t : Data) (x y z : Loss) (w : ℝ), Reserved t x y z w ∧ t.n = (Fintype.card V : ℝ)+2 ∧
      t.C = totalCost F 4 + 2*cost F 4 c := by
  have p := h.toAnchorTriple
  have q := p.rotate
  have r := q.rotate
  obtain ⟨m₁,b₁,q₁,u₁⟩ := p.data crit scr.narrow scr.le
  obtain ⟨m₂,b₂,q₂,u₂⟩ := q.data crit scr.narrow scr.le
  obtain ⟨m₃,b₃,q₃,u₃⟩ := r.data crit scr.narrow scr.le
  exact ⟨_,_,_,_,_,reserved_of_shores h crit scr big low u₁ u₂ u₃,rfl,rfl⟩

end Erdos917.Accounts
