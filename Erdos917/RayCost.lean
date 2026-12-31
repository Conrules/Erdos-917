import Erdos917.RaySlots

/-!
# The four-clique bound with the outside colors and a loss of five
-/

namespace Erdos917.Ray
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} {G F : SimpleGraph V} {v : Fin 4 → V}
    {x y z p q u a b c d : V} {i j k l : Fin 4} {f g : V → Fin 5}
    {D X Y R W H S P : Finset V}

variable [Fintype V]

noncomputable def exterior (F : SimpleGraph V) (v : Fin 4 → V) (k : Fin 4)
    (f : V → Fin 5) :=
  univ.filter fun z => ¬F.Adj (v k) z ∧ Main f k z

theorem mem_exterior :
    z ∈ exterior F v k f ↔ ¬F.Adj (v k) z ∧ Main f k z := by simp [exterior]

theorem Star.test_size (s : Star G F v k) (h : Paint G v k u f)
    (ed : F.Adj (v k) u) (out : u ∉ Set.range v) :
    2*(outNbr F (v k)).card + (exterior F v k f).card ≤
      (∑ i ∈ univ.erase k, lack G (v i)) + 5 := by
  let B := (outNbr F (v k)).erase u
  let A := (univ.erase k).image v
  let X := B \ A
  let Z := exterior F v k f
  have useful : Usable F v k X := by
    intro z zm
    obtain ⟨m,n⟩ := mem_sdiff.mp zm
    have edge := (mem_outNbr F).mp (mem_erase.mp m).2
    refine ⟨edge,?_⟩
    rintro ⟨i,rfl⟩
    have ne : i ≠ k := fun e => edge.ne (congrArg v e.symm)
    exact n (mem_image.mpr ⟨i,mem_erase.mpr ⟨ne,mem_univ _⟩,rfl⟩)
  have ux : u ∉ X := fun m => (mem_erase.mp (mem_sdiff.mp m).1).1 rfl
  have inside : X ⊆ B ∪ Z := fun z m => mem_union_left _ (mem_sdiff.mp m).1
  have main : ∀ z ∈ B ∪ Z, Main f k z := by
    intro z zm
    rcases mem_union.mp zm with m|m
    · obtain ⟨ne,zb⟩ := mem_erase.mp m
      exact s.palette ed out h ((mem_outNbr F).mp zb) ne
    · exact (mem_exterior.mp m).2
  have split : Disjoint B Z :=
    disjoint_left.mpr fun _ m h' => (mem_exterior.mp h').1 ((mem_outNbr F).mp (mem_erase.mp m).2)
  have t := s.slots h out useful ux inside main
  rw [available_total,card_union_of_disjoint split] at t
  have ac : A.card ≤ 3 := card_image_le.trans (by simp)
  have cover : B.card ≤ X.card + A.card := card_le_card_sdiff_add_card
  have b : B.card + 1 = (outNbr F (v k)).card :=
    card_erase_add_one ((mem_outNbr F).mpr ed)
  change 2*(outNbr F (v k)).card+Z.card ≤ _
  omega

/-- The other three degrees are measured in G. No other center is
needed. This is a variant of Theorem R of D. Seijo, erdos-917-c, section 5. -/
theorem Star.cost (s : Star G F v k) (h : Paint G v k u f)
    (ed : F.Adj (v k) u) (out : u ∉ Set.range v) :
    2*Fintype.card V + (exterior F v k f).card ≤
      2*lack F (v k) + (∑ i ∈ univ.erase k, lack G (v i)) + 5 := by
  have a := s.test_size h ed out
  have e := out_lack F (v k)
  omega

theorem Star.choose_target (_s : Star G F v k) (large : 3 < (outNbr F (v k)).card) :
    ∃ u, F.Adj (v k) u ∧ u ∉ Set.range v := by
  by_contra! small
  have t : outNbr F (v k) ⊆ (univ.erase k).image v := by
    intro u m
    have edge := (mem_outNbr F).mp m
    obtain ⟨i,rfl⟩ := small u edge
    exact mem_image.mpr ⟨i,mem_erase.mpr ⟨fun e => edge.ne (congrArg v e.symm),mem_univ _⟩,rfl⟩
  exact large.not_ge ((card_le_card t).trans (card_image_le.trans (by simp)))

theorem Star.base (s : Star G F v k) :
    2*Fintype.card V ≤ 2*lack F (v k) + (∑ i ∈ univ.erase k, lack G (v i)) + 5 := by
  by_cases large : 3 < (outNbr F (v k)).card
  · obtain ⟨u,e,o⟩ := s.choose_target large
    obtain ⟨f,h⟩ := s.paint e o
    exact le_trans (Nat.le_add_right _ _) (s.cost h e o)
  · have p : 0 < ∑ i ∈ univ.erase k, lack G (v i) := by
      obtain ⟨i,m⟩ := card_pos.mp (show 0 < (univ.erase k).card by simp)
      have pos : 0 < lack G (v i) :=
        card_pos.mpr ⟨v i,mem_filter.mpr ⟨mem_univ _,fun t => t.ne rfl⟩⟩
      exact pos.trans_le (single_le_sum (f := fun j => lack G (v j)) (fun _ _ => Nat.zero_le _) m)
    have a := out_lack F (v k)
    omega

end Erdos917.Ray
