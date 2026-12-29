import Erdos917.StopView

/-!
# Missing degree at a fourth anchor, accounting for the reached vertices on each shore
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {a b c x p : V}


theorem common_reaches (le : F ≤ G) (hx : x ∈ common3 F a b c) :
    (shore F a b c ∩ outNbr F x).card ≤ (reached G F a b c).card := by
  apply card_le_card
  intro p hp
  obtain ⟨sh,edge⟩ := mem_inter.mp hp
  exact mem_inter.mpr ⟨sh,mem_contact.mpr ⟨x,hx,(le ((mem_outNbr F).mp edge)).symm⟩⟩

theorem AnchorTriple.common_hits (t : AnchorTriple F a b c) (crit : EdgeCritical G 5)
    (nar : Narrow G F) (le : F ≤ G) (hx : x ∈ common3 F a b c) :
    (common3 F a b c ∩ outNbr F x).card ≤ 2 := by
  by_cases big : 3 ≤ (common3 F a b c).card
  · have empty : common3 F a b c ∩ outNbr F x = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp
      obtain ⟨hu,hp⟩ := mem_inter.mp hp
      exact t.common_independent crit nar le big hx hu (le ((mem_outNbr F).mp hp))
    simp [empty]
  exact (card_le_card inter_subset_left).trans (by omega)

theorem AnchorTriple.stop_raw (t : AnchorTriple F a b c) (crit : EdgeCritical G 5)
    (pair : Coupled G F) (le : F ≤ G) (hx : x ∈ common3 F a b c) :
    19 * Fintype.card V + (shore F a b c).card + (shore F b c a).card +
      (shore F c a b).card + (common3 F a b c).card ≤
    11 * (lack F a + lack F b + lack F c) + 12 * lack F x +
      6 * (missesThree F a b c).card + (reached G F a b c).card +
      (reached G F b c a).card + (reached G F c a b).card + 74 := by
  obtain ⟨ax,bx,cx⟩ := mem_common3.mp hx
  have pay := stop_four_cost crit pair le (fourAt_clique t ax bx cx)
  rw [Fin.sum_univ_four] at pay
  change 19 * Fintype.card V ≤ 11 * (lack F a + lack F b + lack F c + lack F x) +
    (missesThreeOfFour F (fourAt a b c x)).card +
    7 * (missesFour F (fourAt a b c x)).card + 72 at pay
  have one := common_reaches le hx
  have hb : x ∈ common3 F b c a := mem_common3.mpr ⟨bx,cx,ax⟩
  have hc : x ∈ common3 F c a b := mem_common3.mpr ⟨cx,ax,bx⟩
  have two := common_reaches le hb
  have three := common_reaches le hc
  have four := t.common_hits crit pair.narrow le hx
  have cost := ContactCount.fourth_total F a b c x 6 (by decide)
  omega

theorem AnchorTriple.stop_cost (t : AnchorTriple F a b c) (crit : EdgeCritical G 5)
    (pair : Coupled G F) (le : F ≤ G) (q₁ q₂ q₃ : ℕ) (hx : x ∈ common3 F a b c) :
    19 * ((Fintype.card V : ℝ) + 2) + (common3 F a b c).card + (q₁+q₂+q₃ : ℝ) +
      (reachLoss G F a b c q₁ + reachLoss G F b c a q₂ + reachLoss G F c a b q₃) ≤
    11 * (cost F 4 a + cost F 4 b + cost F 4 c) + 12 * cost F 4 x +
      6 * ((missesThree F a b c).card + 5 : ℝ) := by
  have bound : 19 * (Fintype.card V : ℝ) + (shore F a b c).card + (shore F b c a).card +
      (shore F c a b).card + (common3 F a b c).card ≤
    11 * (lack F a + lack F b + lack F c : ℝ) + 12 * lack F x +
      6 * (missesThree F a b c).card + (reached G F a b c).card +
      (reached G F b c a).card + (reached G F c a b).card + 74 :=
    by exact_mod_cast t.stop_raw crit pair le hx
  unfold reachLoss cost
  linarith only [bound]

end Erdos917
