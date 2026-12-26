import Erdos917.GraphAccounts

/-!
# Constructing the data for the quadratic inequality

The sides are recorded in the cyclic order (a,b,c), (b,c,a),
(c,a,b). The auxiliary cost C is the total shifted missing
degree plus twice the third greedy cost.
-/

namespace Erdos917.Accounts
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {a b c : V}

noncomputable def graphData (F : SimpleGraph V) (a b c : V)
    (m₁ b₁ q₁ m₂ b₂ q₂ m₃ b₃ q₃ : ℕ) : Data :=
  ⟨(Fintype.card V : ℝ)+2,(common3 F a b c).card,((missesThree F a b c).card : ℝ)+5,
    side F a b c m₁ b₁ q₁,side F b c a m₂ b₂ q₂,side F c a b m₃ b₃ q₃,
    between F a b c,between F b c a,between F c a b,totalCost F 4 + 2*cost F 4 c⟩

theorem sound_of_shores (h : GreedyTriangle F a b c) (crit : EdgeCritical G 5)
    (pair : Coupled G F) (le : F ≤ G) (low : totalCost F 4 < 0.398*(Fintype.card V : ℝ)^2)
    {m₁ b₁ q₁ m₂ b₂ q₂ m₃ b₃ q₃ : ℕ}
    (u₁ : ShoreData G F a (shore F a b c) m₁ b₁ q₁)
    (u₂ : ShoreData G F b (shore F b c a) m₂ b₂ q₂)
    (u₃ : ShoreData G F c (shore F c a b) m₃ b₃ q₃) :
    Sound (graphData F a b c m₁ b₁ q₁ m₂ b₂ q₂ m₃ b₃ q₃) := by
  have p := h.toAnchorTriple
  have q := p.rotate
  have r := q.rotate
  have ma (z) (_ : z ∈ shore F a b c) := h.first z
  have mb (z) (hz : z ∈ shore F b c a) :=
    h.second z ((mem_outNbr F).mpr ((mem_shore F).mp hz).2.2.2)
  have mc (z) (hz : z ∈ shore F c a b) :=
    h.third z (mem_inter.mpr ⟨(mem_outNbr F).mpr ((mem_shore F).mp hz).2.2.1,
      (mem_outNbr F).mpr ((mem_shore F).mp hz).2.2.2⟩)
  have fa := good_side p crit pair le u₁ ma
  have fb := good_side q crit pair le u₂ mb
  have fc := good_side r crit pair le u₃ mc
  rw [common3_rotate F b c a,common3_rotate F a b c,miss_rotate F b c a,miss_rotate F a b c,
    show cost F 4 c+cost F 4 a+cost F 4 b = cost F 4 a+cost F 4 b+cost F 4 c by ring] at fc
  rw [common3_rotate F a b c,miss_rotate F a b c,
    show cost F 4 b+cost F 4 c+cost F 4 a = cost F 4 a+cost F 4 b+cost F 4 c by ring] at fb
  have last := h.last_bound low
  have n0 := Nat.cast_nonneg (α := ℝ) (Fintype.card V)
  refine ⟨Nat.cast_nonneg _,?_,?_,h.first b,h.bc_cost,?_,?_,?_,fa,fb,fc,
    cyclic_cross p crit pair.narrow le u₁ u₂,cyclic_cross q crit pair.narrow le u₂ u₃,
    cyclic_cross r crit pair.narrow le u₃ u₁,?_,?_,?_⟩
  · change ((common3 F a b c).card : ℝ) ≤ (Fintype.card V : ℝ)+2
    exact_mod_cast (card_le_univ (common3 F a b c)).trans (Nat.le_add_right _ 2)
  · change 0 ≤ ((missesThree F a b c).card : ℝ)+5
    positivity
  · change cost F 4 c ≤ (Fintype.card V : ℝ)+2
    linarith only [last,n0]
  · change cost F 4 a+cost F 4 b ≤ (Fintype.card V : ℝ)+2
    linarith only [h.room]
  · simp only [graphData,Data.sum,side]
    rw [overlap_symm F c a]
    exact p.overlap_count
  · simp only [graphData]
    linarith only [low,last,n0,sq_nonneg (Fintype.card V : ℝ)]
  · simp only [Data.left,Data.base,graphData,side]
    rw [shore_swap F b c a]
    have base := h.shifted_base
    unfold shoreExtra at base
    linarith only [base]
  simp only [Data.left,Data.base,Data.sum,graphData,side]
  rw [shore_swap F b c a]
  have strong := h.shifted_common crit pair le
  unfold shoreExtra at strong
  linarith only [strong]

theorem from_triangle (h : GreedyTriangle F a b c) (crit : EdgeCritical G 5)
    (pair : Coupled G F) (le : F ≤ G) (low : totalCost F 4 < 0.398*(Fintype.card V : ℝ)^2) :
    ∃ t : Data, Sound t ∧ t.n = (Fintype.card V : ℝ)+2 ∧
      t.C = totalCost F 4 + 2*cost F 4 c := by
  have p := h.toAnchorTriple
  have q := p.rotate
  have r := q.rotate
  obtain ⟨m₁,b₁,q₁,u₁⟩ := p.data crit pair.narrow le
  obtain ⟨m₂,b₂,q₂,u₂⟩ := q.data crit pair.narrow le
  obtain ⟨m₃,b₃,q₃,u₃⟩ := r.data crit pair.narrow le
  exact ⟨_,sound_of_shores h crit pair le low u₁ u₂ u₃,rfl,rfl⟩

end Erdos917.Accounts
