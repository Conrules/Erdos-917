import Erdos917.MissStars

/-!
# A common anchor deletion for two vertices with ten or more hits
-/

namespace Erdos917.Terminal
open SimpleGraph Finset
open scoped Classical

variable {A B : Fin 4 → Finset (Fin 4)} {i j k l : Fin 4}

def bad (A : Fin 4 → Finset (Fin 4)) (k : Fin 4) :=
  univ.biUnion fun j => if k ∈ A j then (A j).erase k else ∅

theorem bad_le (A : Fin 4 → Finset (Fin 4)) (k : Fin 4) : (bad A k).card ≤ load A k := by
  unfold bad load
  refine card_biUnion_le.trans (sum_le_sum fun j _ => ?_)
  by_cases h : k ∈ A j
  · simp [h,card_erase_of_mem h,weight]
  simp [h]

theorem covers_of_out (kl : k ≠ l) (out : l ∉ bad A k) : Covers A k l := by
  intro j hk hl
  exact out (mem_biUnion.mpr ⟨j,mem_univ _,by
    rw [if_pos hk]
    exact mem_erase.mpr ⟨kl.symm,hl⟩⟩)

theorem common_pair (a : ∑ j, weight A j ≤ 2) (b : ∑ j, weight B j ≤ 2) :
    ∃ k l, k ≠ l ∧ Covers A k l ∧ Covers B k l := by
  obtain ⟨k,small⟩ := low_center a b
  let S := insert k (bad A k ∪ bad B k)
  have c : S.card ≤ 3 := by
    have h := card_insert_le k (bad A k ∪ bad B k)
    have u := card_union_le (bad A k) (bad B k)
    unfold S
    have := bad_le A k
    have := bad_le B k
    omega
  have out : ∃ l, l ∉ S := by
    by_contra! h
    rw [eq_univ_of_forall h,card_univ,Fintype.card_fin] at c
    omega
  obtain ⟨l,hl⟩ := out
  simp only [S,mem_insert,mem_union,not_or] at hl
  exact ⟨k,l,(Ne.symm hl.1),covers_of_out (Ne.symm hl.1) hl.2.1,covers_of_out (Ne.symm hl.1) hl.2.2⟩

end Erdos917.Terminal
