import Erdos917.LossBounds

/-!
# Realizing all the loss coordinates at once

The shared upper bounds for the two sums are obtained by the nested
greedy count, once for each of the two lower bounds at a common
neighbor. The choices of shores and covers are unchanged.
-/

namespace Erdos917.Accounts
open SimpleGraph Finset
open scoped Classical

structure Totals (t : Data) (x y z : Loss) : Prop where
  inactive : t.u*(2*t.u + (t.a.q+t.b.q+t.d.q)-t.d.c) + (x.f+y.f+z.f) ≤ t.left
  service : t.u*(t.n-2*(t.sum+t.u-t.n)-(t.a.m+t.b.m+t.d.m)+t.u-t.d.c) +
    (x.g+y.g+z.g) ≤ t.left

structure Combined (t : Data) (x y z : Loss) : Prop extends FullContact t, Totals t x y z where
  sideA : WithLoss t.a x t.n t.sum t.u t.ab t.da (2*t.n-t.sum-t.a.c-t.b.c)
  sideB : WithLoss t.b y t.n t.sum t.u t.bd t.ab (2*t.n-t.sum-t.b.c-t.a.c)
  sideD : WithLoss t.d z t.n t.sum t.u t.da t.bd (2*t.n-t.sum-t.d.c-t.a.c)

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {a b c : V}

theorem total_losses (h : GreedyTriangle F a b c) (crit : EdgeCritical G 5)
    (pair : Coupled G F) (le : F ≤ G) (m₁ b₁ q₁ m₂ b₂ q₂ m₃ b₃ q₃ : ℕ) :
    Totals (graphData F a b c m₁ b₁ q₁ m₂ b₂ q₂ m₃ b₃ q₃)
      (losses G F a b c m₁ q₁) (losses G F b c a m₂ q₂) (losses G F c a b m₃ q₃) := by
  have prices := fun z hz => h.toAnchorTriple.loss_totals crit pair le m₁ q₁ m₂ q₂ m₃ q₃
    (z := z) hz
  have first := h.nested_with fun z hz => (prices z hz).1
  have second := h.nested_with fun z hz => (prices z hz).2
  unfold shoreExtra at first second
  constructor <;> simp only [Data.left,Data.base,Data.sum,graphData,side,losses] <;>
    rw [common3_rotate F b c a,common3_rotate F a b c,shore_swap F b c a]
  · linarith only [first]
  linarith only [second]

theorem combined_of_shores (h : GreedyTriangle F a b c) (crit : EdgeCritical G 5)
    (pair : Coupled G F) (le : F ≤ G) (low : totalCost F 4 < 0.398*(Fintype.card V : ℝ)^2)
    {m₁ b₁ q₁ m₂ b₂ q₂ m₃ b₃ q₃ : ℕ}
    (u₁ : ShoreData G F a (shore F a b c) m₁ b₁ q₁)
    (u₂ : ShoreData G F b (shore F b c a) m₂ b₂ q₂)
    (u₃ : ShoreData G F c (shore F c a b) m₃ b₃ q₃) :
    Combined (graphData F a b c m₁ b₁ q₁ m₂ b₂ q₂ m₃ b₃ q₃)
      (losses G F a b c m₁ q₁) (losses G F b c a m₂ q₂) (losses G F c a b m₃ q₃) := by
  have p := h.toAnchorTriple
  have ma (z) (_ : z ∈ shore F a b c) := h.first z
  have mb (z) (hz : z ∈ shore F b c a) :=
    h.second z ((mem_outNbr F).mpr ((mem_shore F).mp hz).2.2.2)
  have mc (z) (hz : z ∈ shore F c a b) :=
    h.third z (mem_inter.mpr ⟨(mem_outNbr F).mpr ((mem_shore F).mp hz).2.2.1,
      (mem_outNbr F).mpr ((mem_shore F).mp hz).2.2.2⟩)
  refine ⟨full_contact_of_shores h crit pair le low u₁ u₂ u₃,
    total_losses h crit pair le _ _ _ _ _ _ _ _ _,?_,?_,?_⟩
  · exact loss_side u₁ p crit pair le ma rfl (Or.inl rfl)
  · simp only [graphData,Data.sum]
    rw [← common3_rotate F a b c]
    apply loss_side u₂ p.rotate crit pair le mb
    · simp only [side]
      ring
    right
    simp only [side,pairPrice]
    ring
  simp only [graphData,Data.sum]
  rw [← common3_rotate F a b c,← common3_rotate F b c a]
  apply loss_side u₃ p.rotate.rotate crit pair le mc
  · simp only [side]
    ring
  left
  simp only [side,pairPrice]
  ring

end Erdos917.Accounts
