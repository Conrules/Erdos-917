import Erdos917.Holes

/-!
# Rank recovery with one witness or a pair of witnesses
-/

namespace Erdos917.Budget
open SimpleGraph Finset
open scoped Classical

variable {X Y I J : Type*} {H : X → Y → Prop} {P : I → Set X} {Q : J → Set Y}
    {x : X} {y : Y}

/-- A single column equation suffices at a position isolated in a witness set.
The row version is obtained by reversing the relation. -/
def Single (H : X → Y → Prop) (P : I → Set X) (x : X) (y : Y) : Prop :=
  ∃ i, x ∈ P i ∧ ∀ u ∈ P i, u ≠ x → ¬ H u y

def Test (H : X → Y → Prop) (P : I → Set X) (Q : J → Set Y) (x : X) (y : Y) : Prop :=
  Certified H P Q x y ∨ Single H P x y ∨ Single (fun v u => H u v) Q y x

variable [Fintype X] [Fintype Y]

omit [Fintype Y] in
theorem Single.zero (h : Single H P x y) (w : X → Y → ℚ)
    (col : ∀ i v, ∑ u ∈ univ.filter (· ∈ P i), w u v = 0)
    (off : ∀ u v, ¬H u v → w u v = 0) : w x y = 0 := by
  obtain ⟨i,hx,only⟩ := h
  have e := col i y
  rw [sum_eq_single_of_mem x (mem_filter.mpr ⟨mem_univ _,hx⟩) (fun u hu ne =>
    off u y (only u (mem_filter.mp hu).2 ne))] at e
  exact e

theorem Test.zero (h : Test H P Q x y) (w : X → Y → ℚ)
    (row : ∀ u j, ∑ v ∈ univ.filter (· ∈ Q j), w u v = 0)
    (col : ∀ i v, ∑ u ∈ univ.filter (· ∈ P i), w u v = 0)
    (off : ∀ u v, ¬H u v → w u v = 0) : w x y = 0 := by
  rcases h with ⟨i,j,br⟩|left|right
  · exact br.zero_flow w (fun u => row u j) (col i) off
  · exact left.zero w col off
  · exact right.zero (fun v u => w u v) (fun j u => row u j) (fun v u => off u v)

theorem test_product [Fintype I] [Fintype J] (cert : ∀ x y, H x y → Test H P Q x y) :
    (Fintype.card X - Fintype.card I) * (Fintype.card Y - Fintype.card J) ≤ missing H := by
  refine (Nat.mul_le_mul (probeKer.lower P (fun _ _ => 1))
    (probeKer.lower Q (fun _ _ => 1))).trans ?_
  apply probe_product
  intro w row col off x y
  by_cases adj : H x y
  · simp only [one_mul] at row col
    exact (cert x y adj).zero w row col off
  · exact off x y adj

end Erdos917.Budget
