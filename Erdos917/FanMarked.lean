import Erdos917.FanPrice

/-!
# Keep the matching charge after adding missing pairs to the price
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {a b c x y : V}
    {A B C D Q P W R I J : Finset V} {i j k : ℕ} {Z H T L M s t α β r w d u : ℝ}

theorem ShoreData.quiet_pair (data : ShoreData G F b B j i k)
    (frame : Anchors F a b c A B) (crit : EdgeCritical G 5)
    (scr : Screened G F) (hx : x ∈ A) (hy : y ∈ A) (xy : G.Adj x y) :
    (k : ℝ) ≤ (lackIn F B x:ℝ)+lackIn F B y := by
  have sub : quiet G B A ⊆ B.filter (fun z => ¬F.Adj x z) ∪
      B.filter (fun z => ¬F.Adj y z) := by
    intro z hz
    obtain ⟨hb,no⟩ := mem_filter.mp hz
    by_cases xz : F.Adj x z
    · exact mem_union_right _ (mem_filter.mpr ⟨hb,fun yz =>
        no ⟨x,hx,y,hy,xy,scr.le xz.symm,scr.le yz.symm⟩⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨hb,xz⟩)
  have h := (data.quiet_lower frame.reverse crit scr.narrow scr.le).trans
    ((card_le_card sub).trans (card_union_le _ _))
  exact_mod_cast h

theorem ShoreData.fan_row {m i' k' : ℕ}
    (h : ShoreData G F a (shore F a b c) m i' k')
    (data : ShoreData G F b (shore F b a c) j i k)
    (tr : AnchorTriple F a b c) (crit : EdgeCritical G 5) (scr : Screened G F)
    (floor : ∀ y ∈ shore F a b c, cost F 4 a ≤ cost F 4 y)
    (hr : 0 ≤ r) (bx : F.Adj b x) (limit : w ≤ cost F 4 c-cost F 4 a)
    (edge : ∀ y ∈ shore F a b c, F.Adj x y →
      w ≤ fanExcess F (shore F b a c) (cost F 4 a) r x+
        fanExcess F (shore F b a c) (cost F 4 a) r y) :
    let A := shore F a b c
    let B := shore F b a c
    let e := fanExcess F B (cost F 4 a) r
    RowPrice m (A.filter (F.Adj x)).card w (e x)
      (extraCost F A (cost F 4 a)+r*holes F A B-m*(pairPrice F a b c+r*k)) := by
  intro A B e t ht cap
  have weights := tr.pair_weights crit scr.toCoupled scr.le floor
  have non (y) (hy : y ∈ A) : 0 ≤ e y :=
    (sub_nonneg.mpr (floor y hy)).trans (fanExcess_le hr F B _ y)
  have l (z) (hz : z ∈ A) (y) (hy : y ∈ A) (zy : G.Adj z y) :=
    mul_le_mul_of_nonneg_left (data.quiet_pair (shore_anchors tr.ab tr.ac tr.bc)
      crit scr hz hy zy) hr
  have pay (z) (hz : z ∈ A) (y) (hy : y ∈ A) (zy : G.Adj z y) :
      pairPrice F a b c+r*k ≤ e z+e y := by
    have raw := l z hz y hy zy
    unfold e fanExcess B
    linarith only [raw,weights.original z hz y hy zy]
  have one (y) (hy : y ∈ A) (xy : F.Adj x y) : t ≤ e y := by
    have pr : w ≤ e x+e y := edge y hy xy
    linarith only [pr,cap]
  have two (z) (hz : z ∈ A) (y) (hy : y ∈ A) (zy : G.Adj z y)
      (xz : F.Adj x z) (xy : F.Adj x y) :
      pairPrice F a b c+r*k+t ≤ e z+e y := by
    have raw := marked_cost crit scr.toCoupled scr.le bx ((mem_shore F).mp hz).2.2.1 xz
      ((mem_shore F).mp hy).2.2.1 xy zy
    have extra := l z hz y hy zy
    have px : t+(cost F 4 x-cost F 4 a) ≤ w :=
      (add_le_add_right (fanExcess_le hr F B (cost F 4 a) x) t).trans cap
    unfold e fanExcess B pairPrice
    linarith only [raw,extra,limit,px]
  have sum : ∑ z ∈ A, e z = extraCost F A (cost F 4 a)+r*holes F A B := fanExcess_sum _ _ _ _ _
  rw [← sum]
  by_cases big : 3 ≤ A.card
  · obtain ⟨I,hi,size⟩ := h.exactCover big
    obtain ⟨_,col⟩ := (shore_anchors tr.ab tr.ac tr.bc).binary crit scr.le scr.narrow
    obtain ⟨_,mat⟩ := hi.matching col
    have v := mat.paired_neighbors non pay one two ht
    rw [size] at v
    linarith only [v]
  have fit := h.targets A (Subset.refl _) fun h => (big h).elim
  have zero : m = 0 := by have := h.cover.trans h.rank; unfold A at fit; omega
  rw [zero,Nat.cast_zero,zero_mul,sub_zero,sub_zero]
  rw [← nsmul_eq_mul,← sum_const]
  exact (sum_le_sum fun _ hx => one _ (mem_filter.mp hx).1 (mem_filter.mp hx).2).trans
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ hx _ => non _ hx))

end Erdos917
