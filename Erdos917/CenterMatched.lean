import Erdos917.CenterPrices
import Erdos917.CenterBudget

/-!
# Graph data at the minimum triangle using its exact cost
-/

namespace Erdos917.Accounts
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {a b c : V} {P : ℝ}

theorem center_matched (t : AnchorTriple F a b c) (best : Cheapest F a b c)
    (crit : EdgeCritical G 5) (scr : Screened G F)
    (cap : CenterLimit G F P)
    (high : centerCost F a ≤ ((Fintype.card V : ℝ)+2)*(Fintype.card V+2))
    (ab : cost F 4 a ≤ cost F 4 b) (bc : cost F 4 b ≤ cost F 4 c)
    (hp : ∀ z, P ≤ cost F 4 z)
    (hd : cost F 4 b+cost F 4 c ≤ (Fintype.card V : ℝ)+2) :
    ∃ x : Data, Chosen x P ∧ MatchesTriangle G F a b c x ∧ x.n = Fintype.card V+2 ∧
      x.sum = cost F 4 a+cost F 4 b+cost F 4 c ∧ x.C = centerCost F a := by
  let n := (Fintype.card V : ℝ)+2
  have low : totalCost F 4 ≤ n*n :=
    (le_add_of_nonneg_right (mul_nonneg (by norm_num : (0:ℝ) ≤ 2)
      (cost_pos F (k := 4) (by norm_num) a).le)).trans high
  have pool : 0 ≤ centerPool F a b c P := by
    simpa only [extraCost,sum_empty] using
      center_budget hp a b c (Y := ∅) (by simp)
  have hc : cost F 4 c ≤ n := by
    unfold n
    linarith only [hd,cost_pos F (k := 4) (by norm_num) b]
  have q := t.rotate
  have r := q.rotate
  have le := scr.le
  have nar := scr.toCoupled.narrow
  obtain ⟨m₁,b₁,q₁,u₁⟩ := t.data crit nar le
  obtain ⟨m₂,b₂,q₂,u₂⟩ := q.data crit nar le
  obtain ⟨m₃,b₃,q₃,u₃⟩ := r.data crit nar le
  have rot₁ : cost F 4 b+cost F 4 c+cost F 4 a = cost F 4 a+cost F 4 b+cost F 4 c := by ring
  have rot₂ : cost F 4 c+cost F 4 a+cost F 4 b = cost F 4 a+cost F 4 b+cost F 4 c := by ring
  have fa := center_side t best crit scr u₁ low cap (Or.inl rfl)
  have fb := center_side q best.rotate crit scr u₂ low cap (Or.inr rfl)
  have fc := center_side r best.rotate.rotate crit scr u₃ low cap (Or.inl rfl)
  rw [common3_rotate F b c a,common3_rotate F a b c,miss_rotate F b c a,miss_rotate F a b c,
    rot₂] at fc
  rw [common3_rotate F a b c,miss_rotate F a b c,rot₁] at fb
  let d : Data := ⟨n,(common3 F a b c).card,((missesThree F a b c).card : ℝ)+5,
    side F a b c m₁ b₁ q₁,side F b c a m₂ b₂ q₂,
    side F c a b m₃ b₃ q₃,between F a b c,between F b c a,between F c a b,centerCost F a⟩
  have prices := fun z hz => t.contact_prices crit scr.toCoupled le u₁ u₂ u₃ (z := z) hz
  have bill (w : ℝ) (rate : ∀ z ∈ common3 F a b c, w ≤ cost F 4 z) :
      d.u*(w-d.d.c) ≤ d.spare P := by
    have bd := center_total (P := P) F a b c rate
    simp only [d,Data.spare,side,n,extraCost_eq] at bd ⊢
    linarith only [bd,pool]
  refine ⟨d,?_,⟨m₁,b₁,q₁,m₂,b₂,q₂,m₃,b₃,q₃,u₁,u₂,u₃,rfl⟩,rfl,rfl,rfl⟩
  refine ⟨Nat.cast_nonneg _,?_,?_,ab,bc,hc,hp a,?_,fa,fb,fc,
    cyclic_cross t crit nar le u₁ u₂,cyclic_cross q crit nar le u₂ u₃,
    cyclic_cross r crit nar le u₃ u₁,?_,?_,?_,?_,?_,?_⟩
  · change ((common3 F a b c).card : ℝ) ≤ (Fintype.card V : ℝ)+2
    exact_mod_cast (card_le_univ (common3 F a b c)).trans (Nat.le_add_right _ 2)
  · change 0 ≤ ((missesThree F a b c).card : ℝ)+5
    positivity
  · simp only [d,Data.sum,side,n]
    rw [overlap_symm F c a]
    exact t.overlap_count
  · exact add_nonneg (sum_nonneg fun z _ => (cost_pos F (k := 4) (by norm_num) z).le)
      (mul_nonneg (by norm_num) (cost_pos F (k := 4) (by norm_num) a).le)
  · exact high
  · have use := bill d.d.c (best.common t)
    simpa only [sub_self,mul_zero] using use
  · have use := bill ((12*d.n - 7*d.sum - 4*d.z)/7) (by
      intro z hz
      obtain ⟨az,bz,cz⟩ := mem_common3.mp hz
      simp only [d,n,Data.sum,side]
      linarith only [t.chain_cost crit scr.toCoupled le az bz cz])
    linarith only [use]
  · exact bill _ fun z hz => (prices z hz).2
  exact bill _ fun z hz => (prices z hz).1

end Erdos917.Accounts
