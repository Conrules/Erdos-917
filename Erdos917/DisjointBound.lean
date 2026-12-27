import Erdos917.CombinedBatch
import Erdos917.ReserveTriangle

/-!
# Reserving both the internal and external payments on every shore
-/

namespace Erdos917
open Finset SimpleGraph
open scoped Classical

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {a b c i j k : V}

theorem combined_reserve (h : GreedyTriangle F a b c) (crit : EdgeCritical G 5)
    (scr : Screened G F) (big : 60 ≤ (Fintype.card V : ℝ))
    (low : totalCost F 4 < 0.3949*(Fintype.card V : ℝ)^2)
    {m r q : ℕ} (s : ShoreData G F i (shore F i j k) m r q)
    (ij : F.Adj i j) (ik : F.Adj i k) (jk : F.Adj j k)
    (side : Chargeable F a b c i (shore F i j k)) :
    let t := ((shore F i j k).card : ℝ) - q
    let f := t-m
    f*(cost F 4 a + 0.2*(Fintype.card V+2)+t-2*cost F 4 i) + f^2/4 +
      m*(2*(Fintype.card V+2 : ℝ) - (cost F 4 i + cost F 4 j + cost F 4 k)
        - cost F 4 i - cost F 4 j) ≤
      exteriorFree F a b c + extraCost F (shore F i j k) (cost F 4 i) := by
  apply s.together h crit scr big low side
    ((shore_anchors ij ik jk).binary crit scr.le scr.toCoupled.narrow)
  intro x hx y hy xy
  obtain ⟨jx,kx⟩ := ((mem_shore F).mp hx).2.2
  obtain ⟨jy,ky⟩ := ((mem_shore F).mp hy).2.2
  linarith only [marked_cost crit scr.toCoupled scr.le jk jx kx jy ky xy]

namespace Accounts

noncomputable def Side.both (s : Side) (n a total other : ℝ) : ℝ :=
  s.batch n a + s.m*(2*n-total-s.c-other)

structure DisjointBound (t : Data) (w : ℝ) : Prop where
  first : t.a.both t.n t.a.c t.sum t.b.c + w ≤ t.left + t.a.D
  second : t.b.both t.n t.a.c t.sum t.a.c + w ≤ t.left + t.b.D
  third : t.d.both t.n t.a.c t.sum t.a.c + w ≤ t.left + t.d.D

theorem disjoint_of_shores (h : GreedyTriangle F a b c) (crit : EdgeCritical G 5)
    (scr : Screened G F) (big : 60 ≤ (Fintype.card V : ℝ))
    (low : totalCost F 4 < 0.3949*(Fintype.card V : ℝ)^2)
    {m₁ b₁ q₁ m₂ b₂ q₂ m₃ b₃ q₃ : ℕ}
    (u₁ : ShoreData G F a (shore F a b c) m₁ b₁ q₁)
    (u₂ : ShoreData G F b (shore F b c a) m₂ b₂ q₂)
    (u₃ : ShoreData G F c (shore F c a b) m₃ b₃ q₃) :
    DisjointBound (graphData F a b c m₁ b₁ q₁ m₂ b₂ q₂ m₃ b₃ q₃)
      (extraCost F (common3 F a b c) (cost F 4 c)) := by
  constructor
  · rw [data_left]
    simp only [Side.both,Side.batch,Side.targets,Data.sum,graphData,side]
    linarith only [combined_reserve h crit scr big low u₁ h.ab h.ac h.bc h.chargeA]
  · rw [data_left]
    have ch := h.chargeB
    rw [shore_swap F b c a] at ch u₂
    simp only [Side.both,Side.batch,Side.targets,Data.sum,graphData,side,shore_swap F b c a]
    linarith only [combined_reserve h crit scr big low u₂ h.ab.symm h.bc h.ac ch]
  rw [data_left]
  simp only [Side.both,Side.batch,Side.targets,Data.sum,graphData,side]
  linarith only [combined_reserve h crit scr big low u₃ h.ac.symm h.bc.symm h.ab h.chargeD]

end Accounts
end Erdos917