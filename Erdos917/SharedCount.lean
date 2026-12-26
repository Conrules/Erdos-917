import Erdos917.Assigned
import Erdos917.ContactPoint

/-!
# Counting two families inside a common neighborhood union

The assigned families are disjoint. Both lie outside all three shores
and outside U. A member is counted twice on the left of the pointwise
inequality only if it belongs to the corresponding intersection on
the right.
-/

namespace Erdos917.ContactCount
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {a b c p : V}
    {W X : Finset V} {m l : ℕ}

omit [Fintype V] in
theorem inter_le {W U H : Finset V} (hw : p ∈ W) :
    hit (H \ U) p ≤ hit (W ∩ H) p := by
  by_cases m : p ∈ H \ U
  · rw [hit_one (A := W ∩ H) (mem_inter.mpr ⟨hw,(mem_sdiff.mp m).1⟩)]
    exact hit_le _ _
  rw [hit_zero m]
  exact Nat.zero_le _

theorem two_point
    (x : Assigned G F a b (shore F a b c) (reached G F a b c) m W)
    (y : Assigned G F b a (shore F b c a) (reached G F b c a) l X) (p : V) :
    hit (contact G (common3 F a b c) \ common3 F a b c) p +
      hit (shore F a b c) p + hit (shore F b c a) p + hit (shore F c a b) p +
      hit (common3 F a b c) p + hit W p + hit X p ≤
    1 + hit (reached G F a b c) p + hit (reached G F b c a) p + hit (reached G F c a b) p +
      hit (W ∩ contact G (common3 F a b c)) p + hit (X ∩ contact G (common3 F a b c)) p := by
  by_cases wp : p ∈ W
  · obtain ⟨miss,out⟩ := x.exterior _ wp
    have pay := inter_le (U := common3 F a b c) (H := contact G (common3 F a b c)) wp
    have nb : p ∉ shore F b c a := fun h => miss ((mem_shore F).mp h).2.2.2
    have nc : p ∉ shore F c a b := fun h => miss ((mem_shore F).mp h).2.2.1
    have nu : p ∉ common3 F a b c := fun h => miss (mem_common3.mp h).1
    have nx : p ∉ X := fun h => miss (y.visible _ h).1
    rw [hit_zero out,hit_zero nb,hit_zero nc,hit_zero nu,hit_zero nx,hit_one wp]
    omega
  rw [hit_zero wp]
  by_cases xp : p ∈ X
  · obtain ⟨miss,out⟩ := y.exterior _ xp
    have pay := inter_le (U := common3 F a b c) (H := contact G (common3 F a b c)) xp
    have na : p ∉ shore F a b c := fun h => miss ((mem_shore F).mp h).2.2.1
    have nc : p ∉ shore F c a b := fun h => miss ((mem_shore F).mp h).2.2.2
    have nu : p ∉ common3 F a b c := fun h => miss (mem_common3.mp h).2.1
    rw [hit_zero out,hit_zero na,hit_zero nc,hit_zero nu,hit_one xp]
    omega
  rw [hit_zero xp]
  have pay := inactive_point F G a b c p
  omega

theorem two_sum (t : AnchorTriple F a b c) (crit : EdgeCritical G 5)
    (nar : Narrow G F) (le : F ≤ G)
    (x : Assigned G F a b (shore F a b c) (reached G F a b c) m W)
    (y : Assigned G F b a (shore F b c a) (reached G F b c a) l X) :
    (contact G (common3 F a b c)).card +
      (shore F a b c).card + (shore F b c a).card + (shore F c a b).card +
      (common3 F a b c).card ≤
    Fintype.card V + 2 + (reached G F c a b).card + m + l + 2 * (overlap F a b + 5) +
      (W ∩ contact G (common3 F a b c)).card + (X ∩ contact G (common3 F a b c)).card := by
  have pay := sum_le_sum (s := univ) fun p _ => two_point x y p
  simp only [sum_add_distrib,hit_sum,sum_const,smul_eq_mul,card_univ,mul_one] at pay
  have inter := t.little_inter crit nar le
  have left := x.count
  have right := y.count
  rw [overlap_symm F b a] at right
  omega

end Erdos917.ContactCount
