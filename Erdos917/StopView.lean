import Erdos917.StopCost
import Erdos917.ChainTriangle
import Erdos917.ContactLoss

/-!
# The correction terms when the fourth anchor lies in a common neighborhood
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {a b c x p : V}


namespace ContactCount

theorem four_list_size (F : SimpleGraph V) (a b c x p : V) :
    (labels F (fourAt a b c x) p).card = hit (absent F a) p + hit (absent F b) p +
      hit (absent F c) p + hit (absent F x) p := by
  unfold labels
  rw [card_filter,Fin.sum_univ_four]
  simp only [hit,mem_absent]
  rfl

set_option maxHeartbeats 600000 in
theorem fourth_point (F : SimpleGraph V) (a b c x p : V) (q : ℕ) (pos : 0 < q) :
    hit (missesThreeOfFour F (fourAt a b c x)) p + (q+1) * hit (missesFour F (fourAt a b c x)) p +
      hit (shore F a b c) p + hit (shore F b c a) p + hit (shore F c a b) p +
      hit (common3 F a b c) p ≤
    hit (absent F x) p + q * hit (missesThree F a b c) p +
      hit (shore F a b c ∩ outNbr F x) p + hit (shore F b c a ∩ outNbr F x) p +
      hit (shore F c a b ∩ outNbr F x) p + hit (common3 F a b c ∩ outNbr F x) p := by
  have eq : p ∈ missesFour F (fourAt a b c x) ↔
      ¬F.Adj a p ∧ ¬F.Adj b p ∧ ¬F.Adj c p ∧ ¬F.Adj x p := by
    rw [mem_missesFour]
    refine ⟨fun h => ⟨h 0,h 1,h 2,h 3⟩,?_⟩
    intro h i
    fin_cases i
    · exact h.1
    · exact h.2.1
    · exact h.2.2.1
    exact h.2.2.2
  have sz := four_list_size F a b c x p
  unfold hit at sz
  simp only [hit,missesThreeOfFour,mem_filter,mem_univ,sz,eq,mem_inter,
    mem_absent,mem_missesThree,mem_shore,mem_common3,mem_outNbr]
  by_cases ap : F.Adj a p <;> by_cases bp : F.Adj b p <;> by_cases cp : F.Adj c p <;>
    by_cases xp : F.Adj x p <;> simp [ap,bp,cp,xp] <;> (first | omega | split_ifs <;> omega)

theorem fourth_total (F : SimpleGraph V) (a b c x : V) (q : ℕ) (pos : 0 < q) :
    (missesThreeOfFour F (fourAt a b c x)).card + (q+1) * (missesFour F (fourAt a b c x)).card +
      (shore F a b c).card + (shore F b c a).card + (shore F c a b).card +
      (common3 F a b c).card ≤
    lack F x + q * (missesThree F a b c).card +
      (shore F a b c ∩ outNbr F x).card + (shore F b c a ∩ outNbr F x).card +
      (shore F c a b ∩ outNbr F x).card + (common3 F a b c ∩ outNbr F x).card := by
  have total := sum_le_sum (s := univ) fun p _ => fourth_point F a b c x p q pos
  simp only [sum_add_distrib,← mul_sum,hit_sum] at total
  exact total

end ContactCount

end Erdos917
