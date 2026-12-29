import Erdos917.FitRows
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Powerset

/-!
# Vanishing sums on the Boolean cube by changing one sign
-/

namespace Erdos917.TraceFit.Cube
open Finset
open scoped Classical

variable {D : Type*} [Fintype D] {k : ℕ} {f : ℕ → ℚ}

noncomputable def char (u : D → ℚ) (s : Finset D) : ℚ :=
  ∏ j ∈ s, u j

noncomputable def negs (u : D → ℚ) : Finset D :=
  univ.filter fun j => u j = -1

def Vanishes (D : Type*) [Fintype D] (k : ℕ) (f : ℕ → ℚ) : Prop :=
  ∀ u : D → ℚ, k < (negs u).card → ∑ s : Finset D, f s.card * char u s = 0

theorem orthogonal {u : D → ℚ} (h : 0 < (negs u).card) :
    ∑ s : Finset D, char u s = 0 := by
  obtain ⟨j,hj⟩ := card_pos.mp h
  have hu := (mem_filter.mp hj).2
  unfold char
  rw [← powerset_univ,← prod_one_add]
  exact prod_eq_zero (mem_univ j) (by simp [hu])

theorem constant (c : ℚ) (k : ℕ) : Vanishes D k (fun _ => c) := by
  intro u h
  rw [← mul_sum,orthogonal (lt_of_le_of_lt (Nat.zero_le k) h),mul_zero]

noncomputable def changeSign (u : D → ℚ) (j i : D) :=
  u i * if i = j then -1 else 1

omit [Fintype D] in
theorem flip_char (u : D → ℚ) (j : D) (s : Finset D) :
    char (changeSign u j) s = char u s * if j ∈ s then -1 else 1 := by
  unfold char changeSign
  rw [prod_mul_distrib]
  congr 1
  exact prod_ite_eq' s j (fun _ => (-1:ℚ))

theorem flip_negs {u : D → ℚ} (j : D) (h : k+1 < (negs u).card) :
    k < (negs (changeSign u j)).card := by
  have sub : negs u ⊆ insert j (negs (changeSign u j)) := by
    intro i hi
    by_cases eq : i = j
    · exact mem_insert.mpr (.inl eq)
    exact mem_insert.mpr (.inr (mem_filter.mpr ⟨mem_univ _,by
      simpa [changeSign,eq] using (mem_filter.mp hi).2⟩))
  have b := (card_le_card sub).trans (card_insert_le j _)
  omega

theorem one_coordinate (hf : Vanishes D k f) {u : D → ℚ}
    (h : k+1 < (negs u).card) (j : D) :
    ∑ s : Finset D, (if j ∈ s then f s.card * char u s else 0) = 0 := by
  have eq : 2 * (∑ s : Finset D, if j ∈ s then f s.card * char u s else 0) =
      (∑ s : Finset D, f s.card * char u s) -
        ∑ s : Finset D, f s.card * char (changeSign u j) s := by
    rw [mul_sum,← sum_sub_distrib]
    apply sum_congr rfl
    intro s _
    rw [flip_char]
    by_cases hj : j ∈ s <;> simp [hj]
    ring
  rw [hf u (by omega),hf _ (flip_negs j h)] at eq
  linarith only [eq]

end Erdos917.TraceFit.Cube
