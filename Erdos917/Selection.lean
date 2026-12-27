import Erdos917.Assigned

/-!
# Choosing the private families before testing visibility

We discard the anchor and keep the whole remaining selection
until the opposite anchor has been specified. Its invisible part
can then be counted jointly with the other shore.
-/

namespace Erdos917
open Finset SimpleGraph
open scoped Classical

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {a : V} {A T S : Finset V}
    {m i q : ℕ}

structure Selection (G F : SimpleGraph V) (a : V) (A T : Finset V) (m : ℕ)
    (S : Finset V) : Prop where
  exterior : ∀ p ∈ S, ¬F.Adj a p ∧ p ∉ A
  distinct : ∀ p ∈ S, p ≠ a
  hit : S ⊆ contact G T
  private_row : ∀ p ∈ S, T.card ≤ lackIn F T p + 1
  size : S.card ≤ T.card
  count : T.card ≤ m + S.card + 3

noncomputable def visiblePart (F : SimpleGraph V) (b : V) (S : Finset V) :=
  S.filter (F.Adj b)

theorem Selection.assigned (s : Selection G F a A T m S) (b : V) :
    Assigned G F a b A T m (visiblePart F b S) := by
  have sub : visiblePart F b S ⊆ S := filter_subset _ _
  refine ⟨fun p hp => s.exterior p (sub hp),fun p hp =>
    ⟨(mem_filter.mp hp).2,s.distinct _ (sub hp)⟩,sub.trans s.hit,
    fun p hp => s.private_row p (sub hp),(card_le_card sub).trans s.size,?_⟩
  have bad : S \ visiblePart F b S ⊆ absent F a ∩ absent F b := by
    intro p hp
    obtain ⟨mem,out⟩ := mem_sdiff.mp hp
    exact mem_inter.mpr ⟨(mem_absent F).mpr (s.exterior _ mem).1,
      (mem_absent F).mpr fun e => out (mem_filter.mpr ⟨mem,e⟩)⟩
  have cnt := card_sdiff_add_card_eq_card sub
  have low := s.count
  have upper := card_le_card bad
  unfold overlap
  omega

theorem ShoreData.selection (s : ShoreData G F a A m i q)
    (le : F ≤ G) (sub : T ⊆ A)
    (targets : 3 ≤ A.card → WitnessSet G F a A T) :
    ∃ S, Selection G F a A T m S := by
  let E := externalHits G F a A T
  have count : T.card ≤ m + E.card + 2 := by
    by_cases big : 3 ≤ A.card
    · obtain ⟨I,hI,eq⟩ := s.exactCover big
      have p := (targets big).witness_rows le hI.ind
      have lt : (lowRows F (A \ I) T).card ≤ m := eq ▸ card_le_card (filter_subset _ _)
      exact (p.trans (Nat.add_le_add_right lt _)).trans (Nat.le_add_right _ _)
    have y := card_le_card sub
    omega
  obtain ⟨S,inc,card⟩ := exists_subset_card_eq (s := E.erase a)
    (min_le_left (E.erase a).card T.card)
  have e (p : V) (hp : p ∈ S) := (mem_erase.mp (inc hp)).2
  have out (p : V) (hp : p ∈ S) := mem_sdiff.mp (mem_filter.mp (mem_filter.mp (e p hp)).1).1
  have size : E.card - 1 ≤ (E.erase a).card := pred_card_le_card_erase
  refine ⟨S,⟨fun p hp => ⟨(mem_absent F).mp (out p hp).1,(out p hp).2⟩,
    fun _ hp => (mem_erase.mp (inc hp)).1,?_,?_,by omega,by omega⟩⟩
  · exact fun p hp => mem_contact.mpr (mem_filter.mp (e p hp)).2
  exact fun p hp => (mem_filter.mp (mem_filter.mp (e p hp)).1).2

end Erdos917
