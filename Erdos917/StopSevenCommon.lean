import Erdos917.StopSeven
import Erdos917.StopCommon

/-!
# Using the one-charge bound with a common fourth anchor
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {a b c x p : V}

theorem AnchorTriple.seven_raw (t : AnchorTriple F a b c) (crit : EdgeCritical G 5)
    (pair : Coupled G F) (le : F ≤ G) (hx : x ∈ common3 F a b c) :
    7 * Fintype.card V + (shore F a b c).card + (shore F b c a).card +
      (shore F c a b).card + (common3 F a b c).card ≤
    4 * (lack F a + lack F b + lack F c) + 5 * lack F x +
      2 * (missesThree F a b c).card + (reached G F a b c).card +
      (reached G F b c a).card + (reached G F c a b).card + 26 := by
  obtain ⟨ax,bx,cx⟩ := mem_common3.mp hx
  have pay := seven_four_cost crit pair le (fourAt_clique t ax bx cx)
  rw [Fin.sum_univ_four] at pay
  change 7 * Fintype.card V ≤ 4 * (lack F a + lack F b + lack F c + lack F x) +
    (missesThreeOfFour F (fourAt a b c x)).card +
    3 * (missesFour F (fourAt a b c x)).card + 24 at pay
  have one := common_reaches le hx
  have hb : x ∈ common3 F b c a := mem_common3.mpr ⟨bx,cx,ax⟩
  have hc : x ∈ common3 F c a b := mem_common3.mpr ⟨cx,ax,bx⟩
  have two := common_reaches le hb
  have three := common_reaches le hc
  have four := t.common_hits crit pair.narrow le hx
  have cost := ContactCount.fourth_total F a b c x 2 (by decide)
  omega

theorem AnchorTriple.seven_cost (t : AnchorTriple F a b c) (crit : EdgeCritical G 5)
    (pair : Coupled G F) (le : F ≤ G) (q₁ q₂ q₃ : ℕ) (hx : x ∈ common3 F a b c) :
    7 * ((Fintype.card V : ℝ) + 2) + (common3 F a b c).card + (q₁+q₂+q₃ : ℝ) +
      (reachLoss G F a b c q₁ + reachLoss G F b c a q₂ + reachLoss G F c a b q₃) ≤
    4 * (cost F 4 a + cost F 4 b + cost F 4 c) + 5 * cost F 4 x +
      2 * ((missesThree F a b c).card + 5 : ℝ) := by
  have bound : 7 * (Fintype.card V : ℝ) + (shore F a b c).card + (shore F b c a).card +
      (shore F c a b).card + (common3 F a b c).card ≤
    4 * (lack F a + lack F b + lack F c : ℝ) + 5 * lack F x +
      2 * (missesThree F a b c).card + (reached G F a b c).card +
      (reached G F b c a).card + (reached G F c a b).card + 26 :=
    by exact_mod_cast t.seven_raw crit pair le hx
  unfold reachLoss cost
  linarith only [bound]

end Erdos917
