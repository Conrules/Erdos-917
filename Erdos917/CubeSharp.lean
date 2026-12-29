import Erdos917.CubeEdge

/-!
# An interpolating kernel which attains its entire outer sphere
-/

namespace Erdos917.TraceFit.Cube
open Finset
open scoped Classical

variable {D : Type*} [Fintype D] {k : ℕ} {f : ℕ → ℚ}

theorem sharp_step (h : Sharp D k f) (a : ℕ) :
    Sharp D (k+1) (fun n => 2*((a:ℚ)-n)*f n) := by
  constructor
  · intro u hu
    rw [step_formula,h.1 _ (by omega),mul_zero,sub_zero]
    exact sum_eq_zero fun i _ => h.1 _ (flip_negs i hu)
  intro u hu sz
  rw [step_formula,h.1 _ (by omega),mul_zero,sub_zero]
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (negs u).card by omega)
  apply sum_pos' _ ⟨j,mem_univ j,?_⟩
  · intro i _
    have le : k ≤ (negs (changeSign u i)).card := by
      have sub : negs u ⊆ insert i (negs (changeSign u i)) := by
        intro t ht
        by_cases eq : t = i
        · exact mem_insert.mpr (.inl eq)
        exact mem_insert.mpr (.inr (mem_filter.mpr ⟨mem_univ _,by
          simpa [changeSign,eq] using (mem_filter.mp ht).2⟩))
      have b := (card_le_card sub).trans (card_insert_le i _)
      omega
    rcases le.eq_or_lt with e|e
    · exact (h.2 _ (flip_signs hu i) e.symm).le
    exact (h.1 _ e).ge
  exact h.2 _ (flip_signs hu j) (by rw [at_negative hj,card_erase_of_mem hj,sz]; omega)

theorem sharp (D : Type*) [Fintype D] (A : Finset ℕ) :
    ∃ f, Sharp D A.card f ∧ ∀ n ∈ A, f n = 0 := by
  induction A using Finset.induction_on with
  | empty => exact ⟨fun _ => 1,sharp_base D,by simp⟩
  | @insert a A ha ih =>
    obtain ⟨f,h,hit⟩ := ih
    rw [card_insert_of_notMem ha]
    refine ⟨_,sharp_step h a,?_⟩
    intro n hn
    rcases mem_insert.mp hn with eq|mem
    · simp [eq]
    simp [hit n mem]


end Erdos917.TraceFit.Cube
