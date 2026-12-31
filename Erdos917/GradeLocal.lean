import Erdos917.GradeBalance
import Erdos917.GradeHistory

/-!
# The weighted bound for one witness
-/

namespace Erdos917.ColumnElim
open Finset Module Submodule
open scoped Classical

variable {X Y J D W : Type*}
  [AddCommGroup D] [Module ℚ D] [FiniteDimensional ℚ D]
  [AddCommGroup W] [Module ℚ W] [FiniteDimensional ℚ W]
  {l t h : ℕ} {P : Finset Y} {R S A : Y → Finset X} {a : Y → X → D}
  {u : Y → X → W} {B : Submodule ℚ W} {c : X → W}
  {L : Y → D →ₗ[ℚ] W}
  {N : Y → Finset X} {C : ∀ y, Chain l (a y) (N y)}

/-- Every band that contains a mark contains at least h occurrences
of the same row among these columns. -/
def RepeatedBands (C : ∀ y, Chain l (a y) (N y)) (P : Finset Y)
    (A : Y → Finset X) (h : ℕ) : Prop :=
  ∀ i < l, Often P (bands C i) (fun y => A y ∩ bands C i y) ∅ h

theorem Display.account (d : Display P N A a u B c L)
    (free : ∀ E, (∀ y, E y ⊆ A y) → Free P E u)
    (freq : RepeatedBands C P A h) (hh : 1 ≤ h) (i : ℕ) (hi : i ≤ l) :
    ∃ V : Submodule ℚ W, Revealed C P u c B i V ∧
      Paid l h i (finrank ℚ V) (volume P (entered C i) A)
        (P.biUnion (entered C i)).card (finrank ℚ B)
        (∑ j ∈ range i, price l j * volume P (bands C j) A) := by
  induction i with
  | zero =>
    have e : entered C 0 = fun _ => ∅ := funext fun y => (C y).base
    refine ⟨B, ⟨le_rfl, ?_⟩, ?_⟩
    · simp [e]
    · have z : P.biUnion (entered C 0) = ∅ := by ext; simp [e]
      rw [z]
      simpa [e, volume] using paid_zero l h (finrank ℚ B)
  | succ i ih =>
    have lt : i < l := hi
    obtain ⟨V, past, bill⟩ := ih lt.le
    obtain ⟨Z, new, inc⟩ := past.more d lt (freq i lt)
    refine ⟨Z, new, ?_⟩
    rw [volume_step, sum_range_succ]
    exact bill.next (past.independent free) hh lt le_rfl inc

theorem Display.weighted [Fintype X] (d : Display P N A a u B c L)
    (free : ∀ E, (∀ y, E y ⊆ A y) → Free P E u)
    (freq : RepeatedBands C P A h) (hh : 1 ≤ h) (hl : 1 ≤ l) :
    (h-1) * (∑ i ∈ range l, price l i * volume P (bands C i) A) ≤
      h*(l*l)*finrank ℚ B + h*l*Fintype.card X := by
  obtain ⟨V, past, bill⟩ := d.account free freq hh l le_rfl
  exact (bill.finish (past.independent free) hl).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (card_le_univ _)) _)


end Erdos917.ColumnElim
