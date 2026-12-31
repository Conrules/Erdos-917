import Erdos917.GradeDual
import Erdos917.ColumnAligned

/-!
# Two estimates for corrected bridge cuts
-/

namespace Erdos917.ColumnElim
open Finset Module Submodule
open scoped Classical

variable {X Y I J : Type*} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
  {P : I → Finset X} {Q : J → Finset Y} {N M : Y → Finset X}
  {E : Y → Finset I} {l h m v : ℕ} {u w : Y → ℕ}

theorem graded_corrected {F : Type*}
    [AddCommGroup F] [Module ℚ F] [FiniteDimensional ℚ F] {b : J → Y → X → F}
    (cert : ∀ y, ∀ x ∈ M y, ∃ i j L R,
      Cut N (P i) (Q j) y x L R ∧ Corrects P E N (Q j) (b j) i R)
    (p : PrivateBound (fun j => (Q j : Set Y)) m) (hh : 1 ≤ h) (hl : 1 ≤ l)
    (slope : ∀ y, w y + (u y)^2 + v^2*(l+1) ≤ 2*u y*v*l) :
    (h-1) * (∑ y, w y * (M y).card) ≤
      (h-1) * (∑ y, (u y)^2 * (l * (E y).card)) +
      v^2 * charges l h m (Fintype.card X) (Fintype.card J)
        (∑ j, finrank ℚ (errorSpace (b j))) := by
  have sub : ∀ y, M y ⊆ N y := by
    intro y x hx
    obtain ⟨i, j, L, R, cut, _⟩ := cert y x hx
    exact cut.edge
  have loc : ∀ y, ∀ x ∈ M y, ∃ j, y ∈ Q j ∧ Isolate (Q j) N (traceVec P E) (b j) y x := by
    intro y x hx
    obtain ⟨i, j, L, R, cut, corr⟩ := cert y x hx
    exact ⟨j, cut.right, corr.isolates cut⟩
  apply (graded_linear sub p loc hh hl slope).trans
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (sum_le_sum fun y _ =>
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (trace_rank P E M y)))) _

theorem graded_aligned
    (cert : ∀ y, ∀ x ∈ M y, ∃ i j L R,
      Cut N (P i) (Q j) y x L R ∧ Aligned E (Q j) i R)
    (p : PrivateBound (fun j => (Q j : Set Y)) m) (hh : 1 ≤ h) (hl : 1 ≤ l)
    (slope : ∀ y, w y + (u y)^2 + v^2*(l+1) ≤ 2*u y*v*l) :
    (h-1) * (∑ y, w y * (M y).card) ≤
      (h-1) * l * (∑ y, (u y)^2 * (E y).card) +
      v^2 * charges l h m (Fintype.card X) (Fintype.card J) 0 := by
  let b := fun (_ : J) (_ : Y) (_ : X) => (0 : ℚ)
  have h0 : (∑ j, finrank ℚ (errorSpace (b j))) = 0 :=
    sum_eq_zero fun _ _ => zero_cost X Y
  have loc : ∀ y, ∀ x ∈ M y, ∃ i j L R,
      Cut N (P i) (Q j) y x L R ∧ Corrects P E N (Q j) (b j) i R := by
    intro y x hx
    obtain ⟨i, j, L, R, cut, ha⟩ := cert y x hx
    exact ⟨i,j,L,R,cut,ha.corrects⟩
  have res := graded_corrected loc p hh hl slope
  rw [h0] at res
  rw [Nat.mul_assoc (h-1) l, Finset.mul_sum _ _ l]
  exact res.trans (le_of_eq (by
    congr 2
    exact sum_congr rfl fun _ _ => Nat.mul_left_comm _ _ _))


end Erdos917.ColumnElim
