import Mathlib.Tactic.Ring
import Erdos917.ColumnLaw

/-!
# A correction to the column values on a bridge cut
-/

namespace Erdos917.ColumnElim
open Finset Module Submodule
open scoped Classical

variable {X Y I J F : Type*} [AddCommGroup F] [Module ℚ F]
  {P : I → Finset X} {N : Y → Finset X} {Q : Finset Y}
  {E : Y → Finset I} {b : Y → X → F}
  {i : I} {y : Y} {x : X} {L : X → Prop} {R : Y → Prop}

noncomputable def bit (p : Prop) : ℚ := if p then 1 else 0

theorem bit_true {p : Prop} (h : p) : bit p = 1 := by simp [bit, h]

theorem bit_false {p : Prop} (h : ¬p) : bit p = 0 := by simp [bit, h]

/-- Coordinates on the exceptional left witnesses for a column. -/
noncomputable def traceVec (P : I → Finset X) (E : Y → Finset I) (y : Y) (x : X) :
    I → ℚ := fun i => bit (i ∈ E y) * bit (x ∈ P i)

theorem trace_rank [Fintype I] (P : I → Finset X) (E : Y → Finset I)
    (N : Y → Finset X) (y : Y) :
    finrank ℚ (rows (traceVec P E y) (N y)) ≤ (E y).card := by
  refine (finrank_mono ?_).trans (rows_bound unitAt (E y))
  rw [rows, span_le]
  rintro _ ⟨x, _, rfl⟩
  let v := traceVec P E y x
  have eq : v = ∑ i ∈ E y, v i • unitAt i := by
    funext i
    by_cases hi : i ∈ E y
    · simp [sum_apply, unitAt, hi]
    · have vi : v i = 0 := by simp only [v, traceVec, bit_false hi, zero_mul]
      simp [sum_apply, unitAt, hi, vi]
  change v ∈ rows unitAt (E y)
  rw [eq]
  exact (rows unitAt (E y)).sum_mem fun i hi => Submodule.smul_mem _ _ (row_mem hi)

/-- The cut associated with a bridge, using the two shores of the box. -/
structure Cut (N : Y → Finset X) (U : Finset X) (Q : Finset Y)
    (y : Y) (x : X) (L : X → Prop) (R : Y → Prop) : Prop where
  left : x ∈ U
  right : y ∈ Q
  edge : x ∈ N y
  yes : L x
  no : ¬R y
  agree : ∀ v ∈ U, ∀ w ∈ Q, v ∈ N w → (v ≠ x ∨ w ≠ y) → (L v ↔ R w)

theorem Cut.of_bridge {U : Finset X}
    (h : Bridge (box (fun v w => v ∈ N w) (U : Set X) (Q : Set Y)) x y) :
    ∃ L R, Cut N U Q y x L R := by
  obtain ⟨⟨hx, hy, e⟩, L, R, yes, no, ok⟩ := h
  exact ⟨L, R, hx, hy, e, yes, no, fun _ hv _ hw vw => ok ⟨hv, hw, vw⟩⟩

theorem Cut.delta {U : Finset X} (h : Cut N U Q y x L R)
    {w : Y} {v : X} (hw : w ∈ Q) (hv : v ∈ N w) :
    unitAt (w,v) (y,x) = bit (v ∈ U) * (bit (L v) - bit (R w)) := by
  rw [unit_value]
  by_cases e : (y,x) = (w,v)
  · obtain ⟨⟩ := e
    rw [if_pos rfl, bit_true h.left, bit_true h.yes, bit_false h.no]
    simp
  rw [if_neg e]
  by_cases vu : v ∈ U
  · have ne : v ≠ x ∨ w ≠ y := by
      by_contra! he
      exact e (Prod.ext he.2.symm he.1.symm)
    rw [propext (h.agree v vu w hw hv ne), sub_self, mul_zero]
  · rw [bit_false vu, zero_mul]

end Erdos917.ColumnElim
