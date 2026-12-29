import Erdos917.PoolOther

/-!
# A rank constraint using all available third anchors
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {a b c x y : V}
    {A W X D U B I : Finset V} {α β d L R w t m T H p q : ℝ}

set_option maxHeartbeats 1300000 in
theorem pooled_rank {τ m i k j i' k' : ℕ} {u t' : ℝ}
    (tr : AnchorTriple F a b c) (crit : EdgeCritical G 5) (scr : Screened G F)
    (rate : TriangleRate F τ) (minimum : ∀ x, u ≤ cost F 4 x)
    (s : ShoreData G F a (shore F a b c) m i k)
    (s' : ShoreData G F b (shore F b a c) j i' k')
    (big : 3 ≤ (shore F a b c).card) (big' : 3 ≤ (shore F b a c).card)
    (floor : ∀ x ∈ shore F a b c ∪ singleView F b c a, cost F 4 a ≤ cost F 4 x)
    (other : ∀ x ∈ shore F b a c, cost F 4 b ≤ cost F 4 x)
    (third : ∀ x ∈ shore F c a b, cost F 4 c ≤ cost F 4 x)
    (pt : 0 < t) (pt' : 0 < t') (order : R ≤ L) :
    let W := shore F a b c ∪ singleView F b c a
    let B := shore F b a c
    let D := shore F c a b
    let T := u+(τ:ℝ)/1000*(Fintype.card V+2)-2*cost F 4 a-cost F 4 b
    let w := pairPrice F a b c
    let E := extraCost F W (cost F 4 a)-m*w
    2*L+R ≤ D.card → 2*L < D.card → 2*t ≤ T →
    extraCost F D (cost F 4 c) ≤ (D.card-2*L)*(w-2*t) →
    E < (L-(cost F 4 a-W.card+m)-t)*T →
    E ≤ ((W.card:ℝ)-2*m-p)*t →
    cost F 4 b-B.card+j+t' ≤ R →
    extraCost F B (cost F 4 b)-j*w ≤ ((B.card:ℝ)-2*j-q)*t' →
    max 0 (2*p-cost F 4 a)*max 0 (2*q-cost F 4 b) ≤ (holes F W B:ℝ) := by
  intro W B D T w E size cap fee paid costL want costR want'
  have left (x) (hx : x ∈ W) : x ≠ a ∧ ¬F.Adj a x ∧ F.Adj b x := by
    rcases mem_union.mp hx with hx|hx
    · obtain ⟨ha,no,bx,_⟩ := (mem_shore F).mp hx
      exact ⟨ha,no,bx⟩
    obtain ⟨bx,_,no⟩ := mem_singleView.mp hx
    exact ⟨fun e => (mem_singleView.mp hx).2.1 (e.symm ▸ tr.ac.symm),no,bx⟩
  have right (x) (hx : x ∈ B) : x ≠ b ∧ ¬F.Adj b x ∧ F.Adj a x := by
    obtain ⟨hb,no,ax,_⟩ := (mem_shore F).mp hx
    exact ⟨hb,no,ax⟩
  have both (x) (hx : x ∈ D) : F.Adj a x ∧ F.Adj b x := ((mem_shore F).mp hx).2.2
  have dw : Disjoint W D :=
    disjoint_left.mpr fun x hx hz => (left x hx).2.1 (both x hz).1
  have db : Disjoint B D :=
    disjoint_left.mpr fun x hx hz => (right x hx).2.1 (both x hz).2
  have sub : W ⊆ absent F a := by
    simp only [W,subset_iff,mem_union,mem_absent,mem_shore,mem_singleView]
    tauto
  have fit : (W.card:ℝ) ≤ cost F 4 a :=
    (Nat.cast_le.mpr (card_le_card sub)).trans (le_add_of_nonneg_right (by norm_num))
  have rows (x) (hx : x ∈ W) := (left x hx).2.2
  have res := s.pool_reserve tr crit scr rate minimum big subset_union_left rows floor
  have price : w ≤ 2*(Fintype.card V+2)-2*cost F 4 b-2*cost F 4 a-cost F 4 c := by
    unfold w pairPrice
    linarith
  have l := res.piece crit scr dw fit (fun z hz => (both z hz).2) third rows price
    (le_refl E) pt fee costL cap paid want
  have tr' : AnchorTriple F b a c := ⟨tr.ab.symm,tr.bc,tr.ac⟩
  have ew : pairPrice F b a c = w := by unfold w pairPrice; ring
  rw [← ew] at want'
  have r := s'.unpaired_piece tr' crit scr big' db other pt' costR want'
  exact l.rank r crit scr.le tr.ab left right both order size

end Erdos917
