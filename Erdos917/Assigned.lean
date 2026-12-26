import Erdos917.InternalRows
import Erdos917.SharedColor
import Erdos917.ShoreData
import Erdos917.TriangleCounts

/-!
# Selecting exterior private neighbors seen by the opposite anchor

For a reached target set T on a shore A, select witnesses outside A
seen by the other specified anchor. At most the cover size, the pair
overlap and three additional points are lost. We can truncate the
selected family to ensure that its size is at most that of T.
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {a b c : V}
    {A T W : Finset V} {m i q : ℕ}

structure Assigned (G F : SimpleGraph V) (a b : V) (A T : Finset V) (m : ℕ)
    (W : Finset V) : Prop where
  exterior : ∀ p ∈ W, ¬F.Adj a p ∧ p ∉ A
  visible : ∀ p ∈ W, F.Adj b p ∧ p ≠ a
  hit : W ⊆ contact G T
  private_row : ∀ p ∈ W, T.card ≤ lackIn F T p + 1
  size : W.card ≤ T.card
  count : T.card ≤ m + W.card + overlap F a b + 3

theorem ShoreData.assigned (s : ShoreData G F a A m i q) (b : V)
    (le : F ≤ G) (sub : T ⊆ A)
    (targets : 3 ≤ A.card → WitnessSet G F a A T) :
    ∃ W, Assigned G F a b A T m W := by
  let E := externalHits G F a A T
  have count : T.card ≤ m + E.card + 2 := by
    by_cases big : 3 ≤ A.card
    · obtain ⟨I,hI,eq⟩ := s.exactCover big
      have p := (targets big).witness_rows le hI.ind
      have lt : (lowRows F (A \ I) T).card ≤ m := eq ▸ card_le_card (filter_subset _ _)
      exact (p.trans (Nat.add_le_add_right lt _)).trans (Nat.le_add_right _ _)
    have y := card_le_card sub
    omega
  let B := (E \ (absent F a ∩ absent F b)).erase a
  have total : E.card ≤ B.card + overlap F a b + 1 := by
    have raw : E.card ≤ (E \ (absent F a ∩ absent F b)).card +
        (absent F a ∩ absent F b).card := card_le_card_sdiff_add_card
    have er : (E \ (absent F a ∩ absent F b)).card - 1 ≤ B.card := pred_card_le_card_erase
    unfold overlap
    omega
  obtain ⟨W,incl,card⟩ := exists_subset_card_eq (s := B) (min_le_left B.card T.card)
  have e (p : V) (hp : p ∈ W) := (mem_sdiff.mp (mem_erase.mp (incl hp)).2).1
  have out (p : V) (hp : p ∈ W) := mem_sdiff.mp (mem_filter.mp (mem_filter.mp (e p hp)).1).1
  refine ⟨W,⟨fun p hp => ⟨(mem_absent F).mp (out p hp).1,(out p hp).2⟩,?_,?_,?_,
    by omega,by omega⟩⟩
  · intro p hp
    obtain ⟨pa,rest⟩ := mem_erase.mp (incl hp)
    have off := (mem_sdiff.mp rest).2
    exact ⟨by_contra fun no => off (mem_inter.mpr ⟨(out p hp).1,(mem_absent F).mpr no⟩),pa⟩
  · exact fun p hp => mem_contact.mpr (mem_filter.mp (e p hp)).2
  · exact fun p hp => (mem_filter.mp (mem_filter.mp (e p hp)).1).2

end Erdos917
