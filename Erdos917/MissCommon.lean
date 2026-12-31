import Erdos917.MissCost
import Erdos917.StopSevenCommon

/-!
# Charging terminal vertices for a common fourth anchor
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {a b c x p : V}

theorem terminals_subset {v : Fin 4 → V} (crit : EdgeCritical G 5)
    (pair : Coupled G F) (le : F ≤ G) (clique : ∀ i j, i ≠ j → F.Adj (v i) (v j)) :
    terminals G F v ⊆ missesFour F v := by
  have all (k) : Center F v k := clique k
  have r := frame_of_two (fun i j h => le (clique i j h)) (all 0) (all 1) (by decide)
  intro z hz
  apply mem_missesFour.mpr
  intro i
  apply (mem_labels (i := i) (v := v)).mp
  rw [r.hidden_all crit pair le all (mem_terminals.mp hz)]
  exact mem_univ _

theorem AnchorTriple.terminals_three (t : AnchorTriple F a b c) (crit : EdgeCritical G 5)
    (pair : Coupled G F) (le : F ≤ G) (hx : x ∈ common3 F a b c) :
    terminals G F (fourAt a b c x) ⊆ missesThree F a b c := by
  obtain ⟨ax,bx,cx⟩ := mem_common3.mp hx
  intro z hz
  have h := mem_missesFour.mp (terminals_subset crit pair le (fourAt_clique t ax bx cx) hz)
  exact mem_missesThree.mpr ⟨h 0,h 1,h 2⟩

theorem AnchorTriple.terminal_raw (t : AnchorTriple F a b c) (crit : EdgeCritical G 5)
    (pair : Coupled G F) (le : F ≤ G) (hx : x ∈ common3 F a b c) :
    7 * Fintype.card V + (shore F a b c).card + (shore F b c a).card +
      (shore F c a b).card + (common3 F a b c).card ≤
    4 * (lack F a + lack F b + lack F c) + 5 * lack F x +
      (missesThree F a b c).card + (terminals G F (fourAt a b c x)).card +
      (reached G F a b c).card +
      (reached G F b c a).card + (reached G F c a b).card + 26 := by
  obtain ⟨ax,bx,cx⟩ := mem_common3.mp hx
  have pay := terminal_seven_cost crit pair le (fourAt_clique t ax bx cx)
  rw [Fin.sum_univ_four] at pay
  change 7 * Fintype.card V ≤ 4 * (lack F a + lack F b + lack F c + lack F x) +
    (missesThreeOfFour F (fourAt a b c x)).card +
    3 * (terminals G F (fourAt a b c x)).card + 24 at pay
  have sub := card_le_card (terminals_subset crit pair le (fourAt_clique t ax bx cx))
  have one := common_reaches le hx
  have hb : x ∈ common3 F b c a := mem_common3.mpr ⟨bx,cx,ax⟩
  have hc : x ∈ common3 F c a b := mem_common3.mpr ⟨cx,ax,bx⟩
  have two := common_reaches le hb
  have three := common_reaches le hc
  have four := t.common_hits crit pair.narrow le hx
  have cost := ContactCount.fourth_total F a b c x 1 (by decide)
  omega

theorem AnchorTriple.terminal_reach (t : AnchorTriple F a b c) (crit : EdgeCritical G 5)
    (pair : Coupled G F) (le : F ≤ G) (q₁ q₂ q₃ : ℕ) (hx : x ∈ common3 F a b c) :
    7 * ((Fintype.card V : ℝ) + 2) + (common3 F a b c).card + (q₁+q₂+q₃ : ℝ) +
      (reachLoss G F a b c q₁ + reachLoss G F b c a q₂ + reachLoss G F c a b q₃) ≤
    4 * (cost F 4 a + cost F 4 b + cost F 4 c) + 5 * cost F 4 x +
      ((missesThree F a b c).card + 5 : ℝ) + (terminals G F (fourAt a b c x)).card := by
  have bound : 7 * (Fintype.card V : ℝ) + (shore F a b c).card + (shore F b c a).card +
      (shore F c a b).card + (common3 F a b c).card ≤
    4 * (lack F a + lack F b + lack F c : ℝ) + 5 * lack F x +
      (missesThree F a b c).card + (terminals G F (fourAt a b c x)).card +
      (reached G F a b c).card +
      (reached G F b c a).card + (reached G F c a b).card + 26 :=
    by exact_mod_cast t.terminal_raw crit pair le hx
  unfold reachLoss cost
  linarith only [bound]

end Erdos917
