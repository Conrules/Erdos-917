import Erdos917.PairSelection
import Erdos917.RestShore

/-!
# Selecting the witnesses after choosing either price for the matching
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] {F G : SimpleGraph V} {a b c : V} {m i q : ℕ}

theorem ShoreData.select_price (s : ShoreData G F a (shore F a b c) m i q)
    (t : AnchorTriple F a b c) (crit : EdgeCritical G 5) (pair : Coupled G F)
    (le : F ≤ G) (floor : ∀ x ∈ shore F a b c, cost F 4 a ≤ cost F 4 x)
    {w₀ : ℝ} (allow : w₀ = pairPrice F a b c ∨ w₀ = pairPrice F a c b)
    (hi : 0 < ((shore F a b c).card : ℝ)-q-m-(overlap F a b+5 : ℝ)) :
    let A := shore F a b c
    ∃ I U T X E p, MaxStable G A I ∧ U ⊆ I ∧ PrivateBatch G F a A T X p ∧
      E ⊆ X ∧ E ⊆ U ∧ (∀ x ∈ E, p x ∈ singleView F b c a) ∧
      (A.card : ℝ)-q-m-(overlap F a b+5 : ℝ) ≤ E.card ∧
      (I.card : ℝ)+m = A.card ∧ (U.card : ℝ)+2*m = A.card ∧
      extraCost F U (cost F 4 a) ≤ extraCost F A (cost F 4 a)-m*w₀ := by
  intro A
  have gt : q+m+overlap F a b+5 < A.card := by
    have raw : (q : ℝ)+m+overlap F a b+5 < (A.card : ℝ) := by linarith only [hi]
    exact_mod_cast raw
  have big : 3 ≤ A.card := by omega
  obtain ⟨I,u,size⟩ := s.exactCover big
  obtain ⟨_,col⟩ := (shore_anchors t.ab t.ac t.bc).binary crit le pair.narrow
  obtain ⟨f,v⟩ := u.matching col
  obtain ⟨T,z,eq⟩ := s.realized big (show m < A.card-q by omega)
  obtain ⟨X,p,w,cnt,away⟩ := z.avoid v size
  obtain ⟨E,sub,dest,raw⟩ := w.select
  let U := I \ (A \ I).image f
  have inside : X ⊆ U := by
    intro x hx
    have ha := z.sub (w.sub hx)
    have avoid := Finset.disjoint_left.mp away hx
    exact mem_sdiff.mpr ⟨Classical.byContradiction fun e => avoid
      (mem_union_left _ (mem_sdiff.mpr ⟨ha,e⟩)),fun h => avoid (mem_union_right _ h)⟩
  have keep : A.card ≤ q+m+overlap F a b+5+E.card := by
    change T.card = A.card-q at eq
    omega
  have bound : (A.card : ℝ) ≤ (q : ℝ)+m+overlap F a b+5+E.card := by exact_mod_cast keep
  have nI : (I.card : ℝ)+m = A.card := by
    have count := card_sdiff_add_card_eq_card u.sub
    rw [size,add_comm] at count
    exact_mod_cast count
  have nU : (U.card : ℝ)+m = I.card := by
    have count := v.unmatched_card
    rw [size] at count
    exact count
  refine ⟨I,U,T,X,E,p,u,sdiff_subset,w,sub,sub.trans inside,dest,by linarith only [bound],
    nI,by linarith only [nI,nU],?_⟩
  obtain ⟨d,pay⟩ : ∃ d, PairWeights G F A (fun z => cost F 4 z-cost F 4 a) w₀ d := by
    rcases allow with rfl | rfl
    · exact ⟨_,t.pair_weights crit pair le floor⟩
    unfold A
    rw [shore_swap F a b c] at floor ⊢
    exact ⟨_,t.swap.pair_weights crit pair le floor⟩
  have pos : 0 ≤ ∑ x ∈ A \ I, pairSlack (fun z => cost F 4 z-cost F 4 a) f w₀ x :=
    sum_nonneg fun x hx => pay.paid v hx
  have sum := v.slack_sum (fun z => cost F 4 z-cost F 4 a) w₀
  rw [size] at sum
  exact (le_add_of_nonneg_left pos).trans sum.le

end Erdos917
