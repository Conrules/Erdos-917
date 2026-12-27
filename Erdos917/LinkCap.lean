import Erdos917.Screened

/-!
# A common-neighborhood cap tied to the minimum cost

If the shifted total cost is small, every original edge has
few common neighbors in the retained graph. The threshold r
in the statement may be chosen before taking the greedy triangle.
-/

namespace Erdos917
open EdgeRows Finset SimpleGraph
open scoped Classical

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {x y : V} {a r : ℝ}

theorem cost_split (F : SimpleGraph V) (A : Finset V)
    (minimum : ∀ z, a ≤ cost F 4 z) :
    (∑ w ∈ A, cost F 4 w) + ((Fintype.card V : ℝ)-A.card)*a ≤ totalCost F 4 := by
  have raw := sum_le_sum (s := univ \ A) fun w _ => minimum w
  rw [sum_const,nsmul_eq_mul,card_sdiff_of_subset (subset_univ _),card_univ,
    Nat.cast_sub (card_le_univ _)] at raw
  unfold totalCost
  rw [add_comm]
  exact (add_le_add_left raw _).trans_eq (sum_sdiff (subset_univ A))

theorem Screened.link_price (h : Screened G F) (e : G.Adj x y)
    (minimum : ∀ z, a ≤ cost F 4 z) :
    ∃ t : ℝ, (link F x y).card ≤ t ∧ t ≤ Fintype.card V ∧
      t^2 + ((Fintype.card V : ℝ) - t)*a ≤
        totalCost F 4 + 0.0001 * (Fintype.card V : ℝ)^2 := by
  rcases (link F x y).eq_empty_or_nonempty with emp | hit
  · refine ⟨0,by rw [emp,card_empty,Nat.cast_zero],Nat.cast_nonneg _,?_⟩
    have lo := cost_split F ∅ minimum
    simp only [sum_empty,card_empty,Nat.cast_zero] at lo
    linarith only [lo,sq_nonneg (Fintype.card V : ℝ)]
  have sub : link F x y ⊆ link G x y := by
    intro z hz
    obtain ⟨u,v⟩ := mem_link.mp hz
    exact mem_link.mpr ⟨h.le u,h.le v⟩
  refine ⟨(link G x y).card,Nat.cast_le.mpr (card_le_card sub),
    Nat.cast_le.mpr (card_le_univ _),?_⟩
  have deficit := h.safe x y e hit
  unfold Deficit at deficit
  push_cast at deficit
  have cmp : ∑ w ∈ link G x y, cost G 4 w ≤ ∑ w ∈ link G x y, cost F 4 w := by
    apply sum_le_sum
    intro w _
    exact add_le_add_left (Nat.cast_le.mpr (lack_antitone h.le w)) _
  linarith only [not_lt.mp deficit,cmp,cost_split F (link G x y) minimum]

theorem Screened.link_cap (h : Screened G F) (e : G.Adj x y)
    (minimum : ∀ z, a ≤ cost F 4 z)
    (low : 8*(totalCost F 4 + 0.0001*(Fintype.card V : ℝ)^2) <
      (8-(2+r)^2)*(Fintype.card V : ℝ)^2) :
    ((link F x y).card : ℝ) + a ≤ (1-r)*Fintype.card V := by
  obtain ⟨t,le,hi,price⟩ := h.link_price e minimum
  by_contra! bad
  have w : (1-r)*Fintype.card V-t ≤ a := by linarith only [le,bad]
  linarith only [price,low,mul_le_mul_of_nonneg_left w (sub_nonneg.mpr hi),
    sq_nonneg (4*t-(2-r)*Fintype.card V)]

theorem Screened.link_806 (h : Screened G F) (e : G.Adj x y)
    (minimum : ∀ z, a ≤ cost F 4 z)
    (low : totalCost F 4 < 0.398*(Fintype.card V : ℝ)^2) :
    ((link F x y).card : ℝ) + a ≤ 0.806 * Fintype.card V := by
  rw [show (0.806 : ℝ) = 1-0.194 by norm_num]
  apply h.link_cap e minimum
  linarith only [low,sq_nonneg (Fintype.card V : ℝ)]

theorem Screened.link_four_fifths (h : Screened G F) (e : G.Adj x y)
    (minimum : ∀ z, a ≤ cost F 4 z)
    (low : totalCost F 4 < 0.3949*(Fintype.card V : ℝ)^2) :
    ((link F x y).card : ℝ) + a ≤ 0.8 * Fintype.card V := by
  rw [show (0.8 : ℝ) = 1-0.2 by norm_num]
  apply h.link_cap e minimum
  linarith only [low]

end Erdos917
