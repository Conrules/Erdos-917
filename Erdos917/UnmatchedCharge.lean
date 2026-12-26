import Erdos917.ObserverCost
import Erdos917.Unmatched

/-!
# A second observer bound after removing the marked pairs

Let p be the difference between the anchor cost and the size of
the shore. If a retained degree d exceeds p+m, then at least d-m
unmatched points pay d-p-m each. A tangent inequality also covers
the complementary case without a division by m.
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

theorem unmatched_tangent {m r d k p δ : ℝ} (hm : 0 ≤ m) (hr : 0 ≤ r)
    (lo : k ≤ d) (pos : 0 ≤ δ) (pay : m+p < d → (d-m)*(d-m-p) ≤ δ) :
    2*r*m*(d+k) ≤ 2*r*m*(2*m+p) + (r^2*m^2 + p^2 + 4*δ) := by
  have one := mul_le_mul_of_nonneg_left lo (show 0 ≤ 2*r*m by positivity)
  rcases le_or_gt d (m+p) with h | h
  · linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ 2*r*m by positivity),
      one,sq_nonneg (r*m-p),pos]
  linarith only [one,pay h,sq_nonneg (2*d-2*m-p-r*m)]

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {a b c x : V}
    {I : Finset V} {m : ℕ} {f : V → V}

noncomputable def pairPrice (F : SimpleGraph V) (a b c : V) : ℝ :=
  2*(Fintype.card V+2 : ℝ) -
      (cost F 4 a + cost F 4 b + cost F 4 c) - cost F 4 a - cost F 4 b

theorem CoverMatch.unmatched_charge (s : CoverMatch G (shore F a b c) I f)
    (t : AnchorTriple F a b c) (crit : EdgeCritical G 5) (pair : Coupled G F) (le : F ≤ G)
    (minimum : ∀ z ∈ shore F a b c, cost F 4 a ≤ cost F 4 z)
    (size : (shore F a b c \ I).card = m) (hx : x ∈ shore F a b c)
    (large : m + (cost F 4 a - (shore F a b c).card) <
      (((shore F a b c).filter (F.Adj x)).card : ℝ)) :
    (((shore F a b c).filter (F.Adj x)).card - (m : ℝ)) *
      (((shore F a b c).filter (F.Adj x)).card - (m : ℝ) -
       (cost F 4 a - (shore F a b c).card)) ≤
    extraCost F (shore F a b c) (cost F 4 a) - m * pairPrice F a b c := by
  let A := shore F a b c
  let D := A.filter (F.Adj x)
  let w := (D.card : ℝ) - m - (cost F 4 a - A.card)
  have pos : 0 ≤ w := by unfold w D A; linarith only [large]
  have len : (m : ℝ) + I.card = A.card := by
    rw [← size]
    exact_mod_cast card_sdiff_add_card_eq_card s.stable.sub
  have bx := ((mem_shore F).mp hx).2.2
  have r : AnchorTriple F b c x := ⟨t.bc,bx.1,bx.2⟩
  have sub : D ⊆ common3 F b c x := by
    intro y hy
    obtain ⟨mem,xy⟩ := mem_filter.mp hy
    have ay := ((mem_shore F).mp mem).2.2
    exact mem_common3.mpr ⟨ay.1,ay.2,xy⟩
  have big : 3 ≤ D.card := by
    have v : (3 : ℝ) ≤ D.card := by
      unfold D A
      linarith only [large,shore_margin F a b c,Nat.cast_nonneg (α := ℝ) m]
    exact_mod_cast v
  have free : ∀ v ∈ D, ∀ u ∈ D, ¬G.Adj v u :=
    fun _ hv _ hu => r.common_independent crit pair.narrow le (big.trans (card_le_card sub))
      (sub hv) (sub hu)
  have earn (z : V) (hz : z ∈ I ∩ D) : w ≤ cost F 4 z - cost F 4 a := by
    have e : (I.card : ℝ) + D.card ≤ cost F 4 z := by
      unfold cost
      exact_mod_cast r.private_union crit pair.narrow le sub s.stable.ind hz
    unfold w
    linarith only [e,len]
  have price : ∀ y ∈ A, ∀ z ∈ A, G.Adj y z →
      pairPrice F a b c ≤ (cost F 4 y - cost F 4 a) + (cost F 4 z - cost F 4 a) := by
    intro y hy z hz yz
    obtain ⟨by',cy⟩ := ((mem_shore F).mp hy).2.2
    obtain ⟨bz,cz⟩ := ((mem_shore F).mp hz).2.2
    unfold pairPrice
    linarith only [marked_cost crit pair le t.bc by' cy bz cz yz]
  have bill := s.with_outside pos minimum price (filter_subset _ _) free earn
  rw [size,add_comm] at bill
  exact le_sub_iff_add_le.mpr bill

end Erdos917
