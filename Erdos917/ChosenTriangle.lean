import Erdos917.ChosenSide

/-!
# Building the minimum-sum account in the graph

Each bound on the common neighborhood uses the same partition
and the same shore expenses. The budget already includes the
shift from the order to the order plus two.
-/

namespace Erdos917.Accounts
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {a b c : V} {P : ℝ}

theorem chosen_triangle (t : AnchorTriple F a b c) (best : Cheapest F a b c)
    (crit : EdgeCritical G 5) (scr : Screened G F)
    (low : totalCost F 4 < 0.3949*(Fintype.card V : ℝ)^2)
    (ab : cost F 4 a ≤ cost F 4 b) (bc : cost F 4 b ≤ cost F 4 c)
    (hp : ∀ z, P ≤ cost F 4 z)
    (hd : cost F 4 b+cost F 4 c ≤ (Fintype.card V : ℝ)+2) :
    ∃ x : Data, Chosen x P ∧ x.n = Fintype.card V+2 ∧
      x.sum = cost F 4 a+cost F 4 b+cost F 4 c ∧ x.C = 0.3949*x.n^2 := by
  let n := (Fintype.card V : ℝ)+2
  have ha : 2*cost F 4 a ≤ n := by unfold n; linarith only [hd,ab,bc]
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
  have fa := chosen_side t best crit scr u₁ low hp (Or.inl rfl)
  have fb := chosen_side q best.rotate crit scr u₂ low hp (Or.inr rfl)
  have fc := chosen_side r best.rotate.rotate crit scr u₃ low hp (Or.inl rfl)
  rw [common3_rotate F b c a,common3_rotate F a b c,miss_rotate F b c a,miss_rotate F a b c,
    rot₂] at fc
  rw [common3_rotate F a b c,miss_rotate F a b c,rot₁] at fb
  let d : Data := ⟨n,(common3 F a b c).card,((missesThree F a b c).card : ℝ)+5,
    side F a b c m₁ b₁ q₁,side F b c a m₂ b₂ q₂,
    side F c a b m₃ b₃ q₃,between F a b c,between F b c a,between F c a b,0.3949*n^2⟩
  have prices := fun z hz => t.contact_prices crit scr.toCoupled le u₁ u₂ u₃ (z := z) hz
  have bill (w : ℝ) (rate : ∀ z ∈ common3 F a b c, w ≤ cost F 4 z) :
      d.u*(w-d.d.c) ≤ d.spare P := by
    have bd := floor_total F a b c low hp ha rate
    simp only [d,Data.spare,side,n,extraCost_eq] at bd ⊢
    linarith only [bd]
  refine ⟨d,?_,rfl,rfl,rfl⟩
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
  · change 0 ≤ (0.3949 : ℝ)*n^2
    positivity
  · change (0.3949 : ℝ)*n^2 ≤ n*n
    linarith only [sq_nonneg n]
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
