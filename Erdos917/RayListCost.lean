import Erdos917.RaySpace

/-!
# The four-clique bound with arbitrary lists valid for the deletions
-/

namespace Erdos917.Ray
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} {G F : SimpleGraph V} {v : Fin 4 → V}
    {x y z p q u a b c d : V} {i j k l : Fin 4} {f g : V → Fin 5}
    {D X Y R W H S P : Finset V}
    {σ : V → V → Fin 5} {T : V → Finset (Fin 4)}

variable [Fintype V]

theorem Star.list_test (s : Star G F v k) (h : Paint G v k u f)
    (ed : F.Adj (v k) u) (out : u ∉ Set.range v) (valid : Permitted G F v k T) :
    2*(outNbr F (v k)).card + (exterior F v k f).card ≤
      (∑ z, (T z).card) + 5 := by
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
  have ex : ∀ x ∈ X, ∃ g, Paint G v k x g :=
    fun x hx => s.paint (useful x hx).1 (useful x hx).2
  choose! σ rows using ex
  have t := s.color_space h useful ux inside main rows (valid _ ed out _ h)
    (fun x hx => valid x (useful x hx).1 (useful x hx).2 _ (rows x hx))
  rw [card_union_of_disjoint split] at t
  have ac : A.card ≤ 3 := card_image_le.trans (by simp)
  have cover : B.card ≤ X.card + A.card := card_le_card_sdiff_add_card
  have b : B.card + 1 = (outNbr F (v k)).card :=
    card_erase_add_one ((mem_outNbr F).mpr ed)
  change 2*(outNbr F (v k)).card+Z.card ≤ _
  omega

/-- The lists may exclude every slot that is never used. -/
theorem Star.list_cost (s : Star G F v k) (h : Paint G v k u f)
    (ed : F.Adj (v k) u) (out : u ∉ Set.range v) (valid : Permitted G F v k T) :
    2*Fintype.card V + (exterior F v k f).card ≤
      2*lack F (v k) + (∑ z, (T z).card) + 5 := by
  have a := s.list_test h ed out valid
  have e := out_lack F (v k)
  omega

end Erdos917.Ray
