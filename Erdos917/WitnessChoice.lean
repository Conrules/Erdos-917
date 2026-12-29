import Erdos917.WitnessSplit

/-!
# A common set of targets for both kinds of private witness
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {a b c x y : V}
    {A T X D P : Finset V} {p : V → V} {α β d k t h L H r : ℝ}

theorem ShoreData.split_batches {m i q : ℕ}
    (s : ShoreData G F a (shore F a b c) m i q) (t : AnchorTriple F a b c)
    (crit : EdgeCritical G 5) (pair : Coupled G F) (le : F ≤ G)
    (floor : ∀ x ∈ shore F a b c, cost F 4 a ≤ cost F 4 x)
    (price : ∀ x ∈ shore F a b c, ∀ y ∈ shore F a b c, G.Adj x y →
      r ≤ (cost F 4 x-cost F 4 a)+(cost F 4 y-cost F 4 a)) :
    let A := shore F a b c
    let y := (A.card:ℝ)-q
    ∃ T E J p, PrivateBatch G F a A T E p ∧ PrivateBatch G F a A T J p ∧
      E.image p ⊆ singleView F b c a ∧ J.image p ⊆ singleView F c a b ∧
      y-m ≤ (E.card:ℝ)+J.card+((missesThree F a b c).card+5 : ℝ) ∧
      (E.card:ℝ)+J.card ≤ y-m ∧
      ((T.card:ℝ) = y ∨ E = ∅ ∧ J = ∅) ∧
      extraCost F E (cost F 4 a)+extraCost F J (cost F 4 a) ≤
        extraCost F A (cost F 4 a)-m*r := by
  intro A y
  have fit : (q:ℝ)+m ≤ A.card := by exact_mod_cast s.size
  obtain ⟨_,col⟩ := (shore_anchors t.ab t.ac t.bc).binary crit le pair.narrow
  by_cases pos : 2 < y-m
  · have high : q+m+2 < A.card := by
      have val : (q:ℝ)+m+2 < A.card := by unfold y at pos; linarith only [pos]
      exact_mod_cast val
    have big : 3 ≤ A.card := by omega
    obtain ⟨I,u,size⟩ := s.exactCover big
    obtain ⟨f,v⟩ := u.matching col
    obtain ⟨T,z,eq⟩ := s.realized big (show m < A.card-q by omega)
    obtain ⟨X,p,w,cnt,away⟩ := z.avoid v size
    obtain ⟨E,J,el,jr,cover,sz,im,im'⟩ := w.split_views
    have eqt : (T.card:ℝ) = y := by
      unfold y A
      rw [eq,Nat.cast_sub (by change q ≤ A.card; omega)]
    have card : (X.card:ℝ) = y-m := by
      change T.card = A.card-q at eq
      rw [cnt,Nat.cast_sub (by omega),eqt]
    have all : (X.card:ℝ) ≤ (E.card:ℝ)+J.card+(missesThree F a b c).card+1 := by
      exact_mod_cast cover
    have upper : (E.card:ℝ)+J.card ≤ (X.card:ℝ) := by exact_mod_cast sz
    refine ⟨T,E,J,p,w.restrict el,w.restrict jr,im,im',by linarith only [all,card],
      upper.trans_eq card,Or.inl eqt,?_⟩
    have dis : Disjoint E J := by
      apply Finset.disjoint_left.mpr
      intro x hx hy
      have fx := mem_singleView.mp (im (mem_image_of_mem p hx))
      have fy := mem_singleView.mp (im' (mem_image_of_mem p hy))
      exact fx.2.1 fy.1
    have h := v.remaining size (w.sub.trans z.sub) away floor price
    have part : extraCost F (E ∪ J) (cost F 4 a) ≤ extraCost F X (cost F 4 a) :=
      sum_le_sum_of_subset_of_nonneg (union_subset el jr)
        fun x hx _ => sub_nonneg.mpr (floor x (z.sub (w.sub hx)))
    refine le_trans ?_ (le_sub_iff_add_le.mpr h)
    unfold extraCost at part ⊢
    rwa [sum_union dis] at part
  have empty : PrivateBatch G F a A ∅ ∅ id := by
    refine ⟨⟨empty_subset _,?_,?_⟩,empty_subset _,?_,?_,?_,?_⟩ <;> simp
  obtain ⟨I,u,size,_⟩ := s.reports
  obtain ⟨f,v⟩ := u.matching col
  have pay := v.extra size floor price
  refine ⟨∅,∅,∅,id,empty,empty,by simp,by simp,?_,?_,Or.inr ⟨rfl,rfl⟩,?_⟩
  · simp only [card_empty,Nat.cast_zero]
    linarith only [not_lt.mp pos,Nat.cast_nonneg (α:=ℝ) (missesThree F a b c).card]
  · simp only [card_empty,Nat.cast_zero]
    unfold y
    linarith only [fit]
  simpa only [extraCost,sum_empty,add_zero] using sub_nonneg.mpr pay

end Erdos917
