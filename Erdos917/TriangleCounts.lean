import Erdos917.CoupledTriangle
import Erdos917.Nested

/-!
# Exact coordinates for the three shores

Use n+2 for the size parameter, add four to each missing degree
and five to both the pair and the triple overlap. The shore sizes
then satisfy exact homogeneous identities.
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {a b c x y : V}

theorem pair_count (F : SimpleGraph V) (a b : V) :
    (outNbr F a ∩ outNbr F b).card + lack F a + lack F b =
      Fintype.card V + overlap F a b := by
  have cover : outNbr F a ∩ outNbr F b = univ \ (absent F a ∪ absent F b) := by
    ext p
    simp [mem_outNbr,mem_absent]
  have sum := card_union_add_card_inter (absent F a) (absent F b)
  rw [cover]
  have tot := card_sdiff_add_card_eq_card (subset_univ (absent F a ∪ absent F b))
  rw [card_univ] at tot
  change _ + (absent F a).card + (absent F b).card =
    _ + (absent F a ∩ absent F b).card
  omega

theorem AnchorTriple.anchor_count (t : AnchorTriple F a b c) :
    (withAnchor F a b c).card = (shore F a b c).card + 1 := by
  have eq : withAnchor F a b c = insert a (shore F a b c) := by
    ext p
    by_cases ha : p = a
    · subst p
      simp [withAnchor,t.ab.symm,t.ac.symm]
    simp [withAnchor,mem_shore,ha]
  rw [eq,card_insert_of_notMem]
  simp [mem_shore]

theorem AnchorTriple.shore_count (t : AnchorTriple F a b c) :
    (shore F a b c).card + 1 + (common3 F a b c).card =
      (outNbr F b ∩ outNbr F c).card := by
  have dis : Disjoint (withAnchor F a b c) (common3 F a b c) :=
    Finset.disjoint_left.mpr fun _ hp hq => (mem_filter.mp hp).2.1 (mem_common3.mp hq).1
  have eq : withAnchor F a b c ∪ common3 F a b c = outNbr F b ∩ outNbr F c := by
    ext p
    by_cases h : F.Adj a p <;> simp [withAnchor,mem_common3,mem_outNbr,h]
  rw [← t.anchor_count,← card_union_of_disjoint dis,eq]

theorem AnchorTriple.shore_size (t : AnchorTriple F a b c) :
    ((shore F a b c).card : ℝ) = (Fintype.card V + 2 : ℝ) - cost F 4 b -
      cost F 4 c - (common3 F a b c).card + (overlap F b c + 5 : ℝ) := by
  have eq : (shore F a b c).card + 1 + (common3 F a b c).card + lack F b + lack F c =
      Fintype.card V + overlap F b c := by rw [t.shore_count,pair_count]
  have cast : ((shore F a b c).card : ℝ) + 1 + (common3 F a b c).card +
      lack F b + lack F c = Fintype.card V + (overlap F b c : ℝ) := by exact_mod_cast eq
  unfold cost
  linarith only [cast]

theorem triple_le_pair (F : SimpleGraph V) (a b c : V) :
    (missesThree F a b c).card ≤ overlap F b c := by
  refine card_le_card ?_
  intro p hp
  obtain ⟨_,h,k⟩ := mem_missesThree.mp hp
  exact mem_inter.mpr ⟨(mem_absent F).mpr h,(mem_absent F).mpr k⟩

theorem AnchorTriple.overlap_count (t : AnchorTriple F a b c) :
    (overlap F b c + 5 : ℝ) + (overlap F a c + 5 : ℝ) + (overlap F a b + 5 : ℝ) +
      (Fintype.card V + 2 : ℝ) =
    cost F 4 a + cost F 4 b + cost F 4 c + (common3 F a b c).card +
      ((missesThree F a b c).card + 5 : ℝ) := by
  have tr := corrected_incidences F a b c
  rw [t.anchor_count,t.flip.anchor_count,t.rotate.rotate.anchor_count] at tr
  have ha := t.shore_count
  have hb := t.flip.shore_count
  have hc := t.rotate.rotate.shore_count
  have eq : common3 F b a c = common3 F a b c := by
    ext p
    simp only [mem_common3]
    tauto
  rw [eq] at hb
  rw [common3_rotate F b c a,common3_rotate F a b c] at hc
  have ab := pair_count F a b
  have ac := pair_count F a c
  have bc := pair_count F b c
  unfold cost
  norm_cast
  omega

end Erdos917
