import Erdos917.UnionSelect
import Erdos917.ShareLocal
import Erdos917.PoolRank

/-!
# Reserve the original matching before extracting low-cost rows
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {a b c : V}
    {m i q : ℕ} {U W D A : Finset V} {α β t H : ℝ}

theorem ShoreData.pool_residual (s : ShoreData G F a (shore F a b c) m i q)
    (t : AnchorTriple F a b c) (crit : EdgeCritical G 5) (pair : Coupled G F)
    (le : F ≤ G) (floor : ∀ x ∈ shore F a b c, cost F 4 a ≤ cost F 4 x)
    (big : 3 ≤ (shore F a b c).card) :
    let A := shore F a b c
    ∃ U ⊆ A, (U.card : ℝ)+2*m = A.card ∧
      extraCost F U (cost F 4 a) ≤ extraCost F A (cost F 4 a)-m*pairPrice F a b c ∧
      (∀ x ∈ U, ∀ y ∈ U, ¬G.Adj x y) ∧
      (∀ x ∈ U, (A.filter (F.Adj x)).card ≤ m) := by
  intro A
  obtain ⟨I,u,size⟩ := s.exactCover big
  obtain ⟨_,col⟩ := (shore_anchors t.ab t.ac t.bc).binary crit le pair.narrow
  obtain ⟨f,v⟩ := u.matching col
  let U := I \ (A \ I).image f
  have sub : U ⊆ I := sdiff_subset
  have nI : (I.card : ℝ)+m = A.card := by
    have count := card_sdiff_add_card_eq_card u.sub
    rw [size,add_comm] at count
    exact_mod_cast count
  have nU : (U.card : ℝ)+m = I.card := by
    have count := v.unmatched_card
    rw [size] at count
    exact count
  refine ⟨U,sub.trans u.sub,by linarith only [nI,nU],?_,?_,?_⟩
  · have pay := t.pair_weights crit pair le floor
    have pos : 0 ≤ ∑ x ∈ A \ I, pairSlack (fun z => cost F 4 z-cost F 4 a) f
        (pairPrice F a b c) x := sum_nonneg fun x hx => pay.paid v hx
    have sum := v.slack_sum (fun z => cost F 4 z-cost F 4 a) (pairPrice F a b c)
    rw [size] at sum
    exact (le_add_of_nonneg_left pos).trans sum.le
  · exact fun x hx y hy => u.ind x (sub hx) y (sub hy)
  intro x hx
  apply le_trans _ size.le
  apply card_le_card
  intro y hy
  obtain ⟨z,e⟩ := mem_filter.mp hy
  exact mem_sdiff.mpr ⟨z,fun h => u.ind _ (sub hx) _ h (le e)⟩

theorem pool_cheap (base : ∀ x ∈ U, α ≤ cost F 4 x)
    (cap : extraCost F U α ≤ H) (t : ℝ) :
    ∃ K ⊆ U, (∀ x ∈ K, cost F 4 x-α < t) ∧ ((U.card:ℝ)-K.card)*t ≤ H := by
  let K := U.filter (fun x => cost F 4 x-α < t)
  have sub : K ⊆ U := filter_subset _ _
  refine ⟨K,sub,fun x hx => (mem_filter.mp hx).2,?_⟩
  have pay (x) (hx : x ∈ U \ K) : t ≤ cost F 4 x-α :=
    le_of_not_gt fun e => (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1,e⟩)
  have sum := sum_le_sum pay
  rw [sum_const,nsmul_eq_mul,card_sdiff_of_subset sub,Nat.cast_sub (card_le_card sub)] at sum
  exact sum.trans ((sum_le_sum_of_subset_of_nonneg sdiff_subset
    (fun x hx _ => sub_nonneg.mpr (base x hx))).trans cap)

end Erdos917
