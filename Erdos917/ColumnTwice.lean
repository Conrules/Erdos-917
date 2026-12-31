import Erdos917.ColumnOrder

/-!
# Counting both orders of the same columns
-/

namespace Erdos917.ColumnElim
open Finset Module Submodule
open scoped Classical

variable {X Y J D W : Type*}
  [AddCommGroup D] [Module ℚ D] [FiniteDimensional ℚ D]
  [AddCommGroup W] [Module ℚ W] [FiniteDimensional ℚ W]
variable {Q : Finset Y} {R A : Y → Finset X} {a : Y → X → D}
  {u : Y → X → W} {B : Submodule ℚ W} {c : X → W}
  {L : Y → D →ₗ[ℚ] W}

/-- Independent target vectors. Only the displayed targets are used. -/
def Free (Q : Finset Y) (A : Y → Finset X) (u : Y → X → W) : Prop :=
  ∀ V : Submodule ℚ W, (∀ y ∈ Q, ∀ x ∈ A y, u y x ∈ V) →
    (∑ y ∈ Q, (A y).card) ≤ finrank ℚ V

theorem Display.before [LinearOrder Y] [Fintype X] (k : ℕ)
    (tr : ∀ y, Trimmed (k+1) (a y) (R y))
    (sub : ∀ y, A y ⊆ R y) (h : Display Q R A a u B c L)
    (free : Free Q A u) :
    k * (∑ y ∈ Q, (shared (· < ·) Q R A y).card) ≤
      (k+1) * finrank ℚ B + Fintype.card X := by
  obtain ⟨V, _, mem, cost⟩ := h.ordered k tr sub
  have d := Nat.mul_le_mul_left (k+1) (free V
    (fun y hy x hx => (mem y hy x (sub y hx)).2))
  have e := card_le_univ (Q.biUnion R)
  omega

theorem mem_shared {r : Y → Y → Prop} {x : X} {y : Y} :
    x ∈ shared r Q R A y ↔ x ∈ A y ∧ ∃ z ∈ Q, r z y ∧ x ∈ R z := by
  simp only [shared, mem_filter]

theorem split_shared [LinearOrder Y] (Q : Finset Y) (R A : Y → Finset X) (y : Y) :
    (shared (· ≠ ·) Q R A y).card ≤
      (shared (· < ·) Q R A y).card + (shared (· > ·) Q R A y).card := by
  refine le_trans (card_le_card ?_) (card_union_le _ _)
  intro x hx
  obtain ⟨xa, z, hz, ne, xz⟩ := mem_shared.mp hx
  apply mem_union.mpr
  rcases lt_or_gt_of_ne ne with h | h
  · exact Or.inl (mem_shared.mpr ⟨xa, z, hz, h, xz⟩)
  · exact Or.inr (mem_shared.mpr ⟨xa, z, hz, h, xz⟩)

/-- A repeated position is seen from an earlier column in at least one
of the two orders. No sampling distribution on Q is required. -/
theorem Display.twice [Fintype Y] [Fintype X] (k : ℕ)
    (tr : ∀ y, Trimmed (k+1) (a y) (R y))
    (sub : ∀ y, A y ⊆ R y) (h : Display Q R A a u B c L)
    (free : Free Q A u) :
    k * (∑ y ∈ Q, (shared (· ≠ ·) Q R A y).card) ≤
      2 * ((k+1) * finrank ℚ B + Fintype.card X) := by
  let : LinearOrder Y := LinearOrder.lift' _ (Fintype.equivFin Y).injective
  have h1 := h.before k tr sub free
  have h2 : k * (∑ y ∈ Q, (shared (· > ·) Q R A y).card) ≤
      (k+1) * finrank ℚ B + Fintype.card X :=
    Display.before (Y := Yᵒᵈ) k tr sub h free
  have s := sum_le_sum (s := Q) (fun y _ => split_shared Q R A y)
  rw [sum_add_distrib] at s
  have l := Nat.mul_le_mul_left k s
  rw [Nat.mul_add] at l
  omega

end Erdos917.ColumnElim
