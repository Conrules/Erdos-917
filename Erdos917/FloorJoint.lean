import Erdos917.FloorBatch
import Erdos917.MatchedTriangle

/-!
# The three private-batch charges at a cheapest triangle
-/

namespace Erdos917.Accounts
open Finset SimpleGraph
open scoped Classical

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {a b c i j k : V} {P : ℝ}

theorem placed_floor (crit : EdgeCritical G 5) (scr : Screened G F)
    (low : totalCost F 4 < 0.3949*(Fintype.card V : ℝ)^2)
    (hp : ∀ x, P ≤ cost F 4 x) (ha : 2*cost F 4 a ≤ 0.8*((Fintype.card V : ℝ)+2))
    {m r q : ℕ} (s : ShoreData G F i (shore F i j k) m r q)
    (ij : F.Adj i j) (ik : F.Adj i k) (jk : F.Adj j k)
    (inside : ∀ x ∈ shore F i j k, cost F 4 i ≤ cost F 4 x)
    (out : ∀ x, ¬F.Adj i x → x ∉ shore F i j k → x ∉ fourParts F a b c) :
    let t := ((shore F i j k).card : ℝ) - q
    let f := t-m
    f*(0.2*(Fintype.card V+2)+t-cost F 4 i) + f^2/4 +
      m*(2*(Fintype.card V+2 : ℝ) - (cost F 4 i + cost F 4 j + cost F 4 k)
        - cost F 4 i - cost F 4 j) ≤
      floorPool F a b c P + extraCost F (shore F i j k) (cost F 4 i) := by
  apply s.floor_joint crit scr low hp ha out inside
    ((shore_anchors ij ik jk).binary crit scr.le scr.toCoupled.narrow)
  intro x hx y hy xy
  obtain ⟨jx,kx⟩ := ((mem_shore F).mp hx).2.2
  obtain ⟨jy,ky⟩ := ((mem_shore F).mp hy).2.2
  linarith only [marked_cost crit scr.toCoupled scr.le jk jx kx jy ky xy]

noncomputable def Side.draw (s : Side) (n S other : ℝ) : ℝ :=
  let f := s.targets-s.m
  f*(0.2*n+s.targets-s.c)+f^2/4+s.m*(2*n-S-s.c-other)-s.D

structure FloorCharges (t : Data) (w : ℝ) : Prop where
  a : t.a.draw t.n t.sum t.b.c ≤ w
  b : t.b.draw t.n t.sum t.a.c ≤ w
  d : t.d.draw t.n t.sum t.a.c ≤ w

theorem MatchesTriangle.draw {x : Data} (h : MatchesTriangle G F a b c x)
    (t : AnchorTriple F a b c) (best : Cheapest F a b c)
    (crit : EdgeCritical G 5) (scr : Screened G F)
    (low : totalCost F 4 < 0.3949*(Fintype.card V : ℝ)^2)
    (hp : ∀ y, P ≤ cost F 4 y) (ha : 2*cost F 4 a ≤ 0.8*((Fintype.card V : ℝ)+2)) :
    FloorCharges x (floorPool F a b c P) := by
  obtain ⟨m₁,b₁,q₁,m₂,b₂,q₂,m₃,b₃,q₃,u₁,u₂,u₃,eq⟩ := h
  rw [eq]
  constructor
  · have out : ∀ y, ¬F.Adj a y → y ∉ shore F a b c → y ∉ fourParts F a b c := by
      simp only [fourParts,mem_union,mem_shore,mem_common3]
      tauto
    simp only [Side.draw,Side.targets,Data.sum,graphData,side]
    linarith only [placed_floor crit scr low hp ha u₁ t.ab t.ac t.bc (best.shore t) out]
  · have out : ∀ y, ¬F.Adj b y → y ∉ shore F b a c → y ∉ fourParts F a b c := by
      simp only [fourParts,mem_union,mem_shore,mem_common3]
      tauto
    have inside := best.rotate.shore t.rotate
    rw [shore_swap F b c a] at inside u₂
    simp only [Side.draw,Side.targets,Data.sum,graphData,side,shore_swap F b c a]
    linarith only [placed_floor crit scr low hp ha u₂ t.ab.symm t.bc t.ac inside out]
  have out : ∀ y, ¬F.Adj c y → y ∉ shore F c a b → y ∉ fourParts F a b c := by
    simp only [fourParts,mem_union,mem_shore,mem_common3]
    tauto
  simp only [Side.draw,Side.targets,Data.sum,graphData,side]
  linarith only [placed_floor crit scr low hp ha u₃ t.ac.symm t.bc.symm t.ab
    (best.rotate.rotate.shore t.rotate.rotate) out]

end Erdos917.Accounts