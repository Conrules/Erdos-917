import Erdos917.FloorSide

/-!
# A uniform account for any ordered retained triangle
-/

namespace Erdos917.Accounts
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {a b c : V}

theorem uniform_triangle (t : AnchorTriple F a b c) (crit : EdgeCritical G 5)
    (scr : Screened G F) (low : totalCost F 4 < 0.3949*(Fintype.card V : ℝ)^2)
    (ab : cost F 4 a ≤ cost F 4 b) (bc : cost F 4 b ≤ cost F 4 c)
    (hp : ∀ z, thresholdCost (Fintype.card V+2) (cost F 4 a+cost F 4 b+cost F 4 c) ≤
      cost F 4 z) :
    ∃ x : Data, Uniform x ∧ x.n = Fintype.card V+2 ∧ x.C = 0.3949*x.n^2 := by
  let p := thresholdCost (Fintype.card V+2) (cost F 4 a+cost F 4 b+cost F 4 c)
  let n := (Fintype.card V : ℝ)+2
  have ha : 2*cost F 4 a ≤ n := by
    have lo := hp a
    unfold thresholdCost at lo
    unfold n
    linarith only [lo,ab,bc,Nat.cast_nonneg (α := ℝ) (Fintype.card V)]
  have hc : cost F 4 c ≤ n := by
    have lo := hp a
    unfold thresholdCost at lo
    unfold n
    linarith only [lo,cost_pos F (k := 4) (by norm_num) b,Nat.cast_nonneg (α := ℝ) (Fintype.card V)]
  have q := t.rotate
  have r := q.rotate
  have le := scr.le
  have nar := scr.toCoupled.narrow
  obtain ⟨m₁,b₁,q₁,u₁⟩ := t.data crit nar le
  obtain ⟨m₂,b₂,q₂,u₂⟩ := q.data crit nar le
  obtain ⟨m₃,b₃,q₃,u₃⟩ := r.data crit nar le
  have rot₁ : cost F 4 b+cost F 4 c+cost F 4 a = cost F 4 a+cost F 4 b+cost F 4 c := by ring
  have rot₂ : cost F 4 c+cost F 4 a+cost F 4 b = cost F 4 a+cost F 4 b+cost F 4 c := by ring
  have fa := floor_side t crit scr u₁ low (p := p) rfl hp (Or.inl rfl)
  have fb := floor_side q crit scr u₂ low (p := p) (by rw [rot₁]) hp (Or.inr rfl)
  have fc := floor_side r crit scr u₃ low (p := p) (by rw [rot₂]) hp (Or.inl rfl)
  rw [common3_rotate F b c a,common3_rotate F a b c,miss_rotate F b c a,miss_rotate F a b c,
    rot₂] at fc
  rw [common3_rotate F a b c,miss_rotate F a b c,rot₁] at fb
  let d : Data := ⟨n,(common3 F a b c).card,((missesThree F a b c).card : ℝ)+5,
    atPrice (side F a b c m₁ b₁ q₁) p,atPrice (side F b c a m₂ b₂ q₂) p,
    atPrice (side F c a b m₃ b₃ q₃) p,between F a b c,between F b c a,between F c a b,0.3949*n^2⟩
  have prices := fun z hz => t.contact_prices crit scr.toCoupled le u₁ u₂ u₃ (z := z) hz
  have first := floor_total F a b c low hp ha fun z hz => (prices z hz).1
  have second := floor_total F a b c low hp ha fun z hz => (prices z hz).2
  refine ⟨d,?_,rfl,rfl⟩
  refine ⟨Nat.cast_nonneg _,?_,?_,ab,bc,hc,hp a,?_,fa,fb,fc,
    priced_cross (cyclic_cross t crit nar le u₁ u₂) p,
    priced_cross (cyclic_cross q crit nar le u₂ u₃) p,
    priced_cross (cyclic_cross r crit nar le u₃ u₁) p,?_,?_,?_,?_⟩
  · change ((common3 F a b c).card : ℝ) ≤ (Fintype.card V : ℝ)+2
    exact_mod_cast (card_le_univ (common3 F a b c)).trans (Nat.le_add_right _ 2)
  · change 0 ≤ ((missesThree F a b c).card : ℝ)+5
    positivity
  · simp only [d,Data.sum,atPrice,side,n]
    rw [overlap_symm F c a]
    exact t.overlap_count
  · change 0 ≤ (0.3949 : ℝ)*n^2
    positivity
  · change (0.3949 : ℝ)*n^2 ≤ n*n
    linarith only [sq_nonneg n]
  · simp only [d,price_eq]
    exact first
  simp only [d,price_eq]
  exact second

end Erdos917.Accounts