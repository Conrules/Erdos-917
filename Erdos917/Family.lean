import Erdos917.GridCore
import Mathlib.Data.Fintype.Option
import Mathlib.Tactic.Linarith

/-!
# An unbounded family of six-critical graphs

For a positive integer `t` the grid has side length `32*t`. Use
`32*t^2 + 1` vertices in each of the other parts. The two extra
vertices allow us to choose one common background coloring.
-/

namespace Erdos917.Grid
open SimpleGraph

abbrev Rows (t : ℕ) := Fin (32*t)
abbrev Board (t : ℕ) := Rows t × Rows t
abbrev Side (t : ℕ) := Rows t × Fin t

theorem card_board (t : ℕ) : Fintype.card (Board t) = 1024 * t ^ 2 := by
  simp only [Board, Rows, Fintype.card_prod, Fintype.card_fin]
  ring

theorem card_side (t : ℕ) : Fintype.card (Side t) = 32 * t ^ 2 := by
  simp only [Side, Rows, Fintype.card_prod, Fintype.card_fin]
  ring

theorem board_nonempty {t : ℕ} (ht : 0 < t) : Nonempty (Board t) := by
  apply Fintype.card_pos_iff.mp
  rw [card_board]
  positivity

theorem side_nonempty {t : ℕ} (ht : 0 < t) : Nonempty (Side t) := by
  apply Fintype.card_pos_iff.mp
  rw [card_side]
  positivity

/-- The graph order is between the size of the grid and an explicit
upper bound including every auxiliary vertex. -/
theorem family (t : ℕ) (ht : 0 < t) :
    ∃ n : ℕ, 1024 * t ^ 2 ≤ n ∧ n ≤ 1824 * t ^ 2 ∧
      ∃ G : SimpleGraph (Fin n), StrictCritical G 6 ∧ EdgeCritical G 5 ∧
        Nonempty (Triple G (Board t) (Option (Side t))) := by
  let p : Option (Side t) → Rows t
    | none => ⟨0,by omega⟩
    | some i => i.1
  have onto : Function.Surjective p := fun x => ⟨some (x,⟨0,ht⟩),rfl⟩
  obtain ⟨n,hn,G,st,crit,⟨T⟩⟩ := exists_triple onto
  refine ⟨n,?_,?_,G,st,crit,⟨T⟩⟩
  · have b := Fintype.card_le_of_injective T.z T.zi
    rw [Fintype.card_fin] at b
    rw [← card_board]
    exact b
  · rw [Fintype.card_option,card_side] at hn
    simp only [Rows,Fintype.card_fin] at hn
    nlinarith [Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt ht)]

end Erdos917.Grid
