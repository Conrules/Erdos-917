import Erdos917.Selection
import Erdos917.SharedCount
import Erdos917.TriangleCounts

/-!
# Charging the overlap only once

A point outside the common-neighborhood union may belong to both
selections. Inside that union a point missing a and b cannot serve
both reached shores if it sees c. Only a point missing all three
anchors can then need a second charge.
-/

namespace Erdos917.ContactCount
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {a b c p : V}
    {W X : Finset V} {m l : ℕ}

theorem double_absent (t : AnchorTriple F a b c) (crit : EdgeCritical G 5)
    (pair : Coupled G F) (le : F ≤ G)
    (x : Selection G F a (shore F a b c) (reached G F a b c) m W)
    (y : Selection G F b (shore F b c a) (reached G F b c a) l X)
    (wp : p ∈ W) (xp : p ∈ X) (hit : p ∈ contact G (common3 F a b c)) :
    p ∈ missesThree F a b c := by
  refine mem_missesThree.mpr ⟨(x.exterior _ wp).1,(y.exterior _ xp).1,?_⟩
  intro cp
  apply t.rotate.rotate.no_double crit pair le cp (x.distinct _ wp) _ (x.hit wp) (y.hit xp)
  rw [common3_rotate F b c a,common3_rotate F a b c]
  exact hit

theorem paired_point (t : AnchorTriple F a b c) (crit : EdgeCritical G 5)
    (pair : Coupled G F) (le : F ≤ G)
    (x : Selection G F a (shore F a b c) (reached G F a b c) m W)
    (y : Selection G F b (shore F b c a) (reached G F b c a) l X) (p : V) :
    hit (contact G (common3 F a b c) \ common3 F a b c) p +
      hit (shore F a b c) p + hit (shore F b c a) p + hit (shore F c a b) p +
      hit (common3 F a b c) p + hit W p + hit X p ≤
    1 + hit (reached G F a b c) p + hit (reached G F b c a) p + hit (reached G F c a b) p +
      hit (visiblePart F b W ∩ contact G (common3 F a b c)) p +
      hit (visiblePart F a X ∩ contact G (common3 F a b c)) p +
      hit (absent F a ∩ absent F b) p + hit (missesThree F a b c) p := by
  have cap := hit_le (contact G (common3 F a b c) \ common3 F a b c) p
  by_cases wp : p ∈ W
  · obtain ⟨miss,out⟩ := x.exterior _ wp
    have nb : p ∉ shore F b c a := fun h => miss ((mem_shore F).mp h).2.2.2
    have nc : p ∉ shore F c a b := fun h => miss ((mem_shore F).mp h).2.2.1
    have nu : p ∉ common3 F a b c := fun h => miss (mem_common3.mp h).1
    rw [hit_zero out,hit_zero nb,hit_zero nc,hit_zero nu,hit_one wp]
    by_cases xp : p ∈ X
    · have ov : p ∈ absent F a ∩ absent F b := by simp [miss,(y.exterior _ xp).1]
      rw [hit_one xp,hit_one ov]
      by_cases d : p ∈ contact G (common3 F a b c) \ common3 F a b c
      · rw [hit_one (double_absent t crit pair le x y wp xp (mem_sdiff.mp d).1)]
        omega
      rw [hit_zero d]
      omega
    rw [hit_zero xp]
    by_cases bp : F.Adj b p
    · have raw := inter_le (U := common3 F a b c) (H := contact G (common3 F a b c))
        (W := visiblePart F b W) (mem_filter.mpr ⟨wp,bp⟩)
      omega
    rw [hit_one (show p ∈ absent F a ∩ absent F b by simp [miss,bp])]
    omega
  rw [hit_zero wp]
  by_cases xp : p ∈ X
  · obtain ⟨miss,out⟩ := y.exterior _ xp
    have na : p ∉ shore F a b c := fun h => miss ((mem_shore F).mp h).2.2.1
    have nc : p ∉ shore F c a b := fun h => miss ((mem_shore F).mp h).2.2.2
    have nu : p ∉ common3 F a b c := fun h => miss (mem_common3.mp h).2.1
    rw [hit_zero out,hit_zero na,hit_zero nc,hit_zero nu,hit_one xp]
    by_cases ap : F.Adj a p
    · have raw := inter_le (U := common3 F a b c) (H := contact G (common3 F a b c))
        (W := visiblePart F a X) (mem_filter.mpr ⟨xp,ap⟩)
      omega
    rw [hit_one (show p ∈ absent F a ∩ absent F b by simp [ap,miss])]
    omega
  rw [hit_zero xp]
  have pay := inactive_point F G a b c p
  omega

theorem paired_sum (t : AnchorTriple F a b c) (crit : EdgeCritical G 5)
    (pair : Coupled G F) (le : F ≤ G)
    (x : Selection G F a (shore F a b c) (reached G F a b c) m W)
    (y : Selection G F b (shore F b c a) (reached G F b c a) l X) :
    (contact G (common3 F a b c)).card +
      (shore F a b c).card + (shore F b c a).card + (shore F c a b).card +
      (common3 F a b c).card ≤
    Fintype.card V + 2 + (reached G F c a b).card + m + l +
      (overlap F a b + 5) + ((missesThree F a b c).card + 5) +
      (visiblePart F b W ∩ contact G (common3 F a b c)).card +
      (visiblePart F a X ∩ contact G (common3 F a b c)).card := by
  have pay := sum_le_sum (s := univ) fun p _ => paired_point t crit pair le x y p
  simp only [sum_add_distrib,hit_sum,sum_const,smul_eq_mul,card_univ,mul_one] at pay
  have inter := t.little_inter crit pair.narrow le
  have left := x.count
  have right := y.count
  unfold overlap
  omega

end Erdos917.ContactCount
