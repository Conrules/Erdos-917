import Erdos917.RootedRelation

/-!
# Deletion of a minimum closed neighborhood
-/

namespace Erdos917.Rooted
open Finset
open scoped Classical

variable {V : Type*} {R : V → V → Prop}

def Separated (R : V → V → Prop) (T : Finset V) : Prop :=
  ∀ x ∈ T, ∀ y ∈ T, R x y → x = y

theorem square_bound (self : ∀ x, R x x) (symm : ∀ {x y}, R x y → R y x)
    (m : ℕ) (S : Finset V)
    (small : ∀ T ⊆ S, Separated R T → T.card ≤ m) :
    (S.card : ℝ)^2 ≤ m * volume R S := by
  induction m generalizing S with
  | zero =>
    have empty : S = ∅ := by
      by_contra non
      obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr non
      have le := small {x} (singleton_subset_iff.mpr hx) (by
        intro i hi j hj _
        exact (mem_singleton.mp hi).trans (mem_singleton.mp hj).symm)
      simp at le
    simp [empty]
  | succ m ih =>
    rcases S.eq_empty_or_nonempty with empty | non
    · simp [empty,volume]
    obtain ⟨x,hx,best⟩ := exists_min_image S (fun y => (near R S y).card) non
    let A := near R S x
    have sub : A ⊆ S := filter_subset _ _
    have reduced : ∀ T ⊆ S \ A, Separated R T → T.card ≤ m := by
      intro T subT ind
      have out (y : V) (hy : y ∈ T) : ¬R x y := fun rel =>
        (mem_sdiff.mp (subT hy)).2 (mem_filter.mpr ⟨(mem_sdiff.mp (subT hy)).1,rel⟩)
      have fresh : x ∉ T := fun hy => out x hy (self x)
      have sep : Separated R (insert x T) := by
        intro y hy z hz rel
        rcases mem_insert.mp hy with h₁ | h₁ <;> rcases mem_insert.mp hz with h₂ | h₂
        · exact h₁.trans h₂.symm
        · exact (out z h₂ (h₁ ▸ rel)).elim
        · exact (out y h₁ (symm (h₂ ▸ rel))).elim
        exact ind y h₁ z h₂ rel
      have le := small _ (insert_subset_iff.mpr ⟨hx,subT.trans sdiff_subset⟩) sep
      rw [card_insert_of_notMem fresh] at le
      omega
    have subBound := ih _ reduced
    have lower := square_step (Nat.cast_nonneg _) (volume_nonneg R (S \ A)) subBound
      (remove_near R S x best)
    have sz : (A.card : ℝ)+((S \ A).card : ℝ) = S.card := by
      have le := card_le_card sub
      have eq : A.card + (S \ A).card = S.card := by
        rw [card_sdiff_of_subset sub]
        omega
      exact_mod_cast eq
    rw [Nat.cast_succ]
    rw [← sz]
    exact lower

end Erdos917.Rooted
