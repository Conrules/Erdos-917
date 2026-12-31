import Erdos917.ColumnCut

/-!
# The one-sided estimate for corrected bridge cuts
-/

namespace Erdos917.ColumnElim
open Finset Module Submodule
open scoped Classical

variable {X Y I J F : Type*} [AddCommGroup F] [Module ℚ F]
  {P : I → Finset X} {N : Y → Finset X} {Q : Finset Y}
  {E : Y → Finset I} {b : Y → X → F}
  {i : I} {y : Y} {x : X} {L : X → Prop} {R : Y → Prop}

/-- Correct the column labels by changing them only at exceptional
incidences. The corrected labels must be row functions up to errors
from a fixed linear space. -/
def Corrects (P : I → Finset X) (E : Y → Finset I)
    (N : Y → Finset X) (Q : Finset Y) (b : Y → X → F) (i : I) (R : Y → Prop) : Prop :=
  ∃ (g : Y → ℚ) (h : X → ℚ) (z : F →ₗ[ℚ] ℚ),
    (∀ w ∈ Q, i ∉ E w → g w = bit (R w)) ∧
    ∀ w ∈ Q, ∀ v ∈ N w, h v - bit (v ∈ P i) * g w = z (b w v)

theorem Corrects.isolates (corr : Corrects P E N Q b i R)
    (cut : Cut N (P i) Q y x L R) :
    Isolate Q N (traceVec P E) b y x := by
  obtain ⟨g, h, z, same, err⟩ := corr
  let c : X → ℚ := fun v => bit (v ∈ P i) * bit (L v) - h v
  let l : Y → (I → ℚ) →ₗ[ℚ] ℚ := fun w =>
    (g w - bit (R w)) • (LinearMap.proj i)
  refine ⟨c, l, z, ?_⟩
  intro w hw v hv
  have ev : l w (traceVec P E w v) =
      (g w - bit (R w)) * bit (v ∈ P i) := by
    change (g w - bit (R w)) * (bit (i ∈ E w) * bit (v ∈ P i)) = _
    by_cases good : i ∈ E w
    · rw [bit_true good, one_mul]
    · rw [same w hw good, sub_self, zero_mul, zero_mul]
  rw [cut.delta hw hv, ev, ← err w hw v hv]
  unfold c
  ring

variable [Fintype X] [Fintype Y] [Fintype I] [Fintype J] [FiniteDimensional ℚ F]
  {M : Y → Finset X} {U : J → Finset Y} {Z : J → Y → X → F} {m : ℕ}

theorem bridge_rank
    (cert : ∀ y, ∀ x ∈ M y, ∃ i j L R,
      Cut N (P i) (U j) y x L R ∧ Corrects P E N (U j) (Z j) i R)
    (p : PrivateBound (fun j => (U j : Set Y)) m) (k : ℕ) :
    k * (∑ y, (M y).card) ≤
      k * ((k+1) * (∑ y, finrank ℚ (rows (traceVec P E y) (N y))) + Fintype.card X * m) +
      2 * ((k+1) * (∑ j, finrank ℚ (errorSpace (Z j))) + Fintype.card J * Fintype.card X) := by
  apply scalar_count _ _ p k
  · intro y x hx
    obtain ⟨i, j, L, R, cut, _⟩ := cert y x hx
    exact cut.edge
  · intro y x hx
    obtain ⟨i, j, L, R, cut, corr⟩ := cert y x hx
    exact ⟨j, cut.right, corr.isolates cut⟩

theorem bridge_count
    (cert : ∀ y, ∀ x ∈ M y, ∃ i j L R,
      Cut N (P i) (U j) y x L R ∧ Corrects P E N (U j) (Z j) i R)
    (p : PrivateBound (fun j => (U j : Set Y)) m) (k : ℕ) :
    k * (∑ y, (M y).card) ≤
      k * ((k+1) * (∑ y, (E y).card) + Fintype.card X * m) +
      2 * ((k+1) * (∑ j, finrank ℚ (errorSpace (Z j))) + Fintype.card J * Fintype.card X) := by
  refine (bridge_rank cert p k).trans ?_
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.add_le_add_right
    (Nat.mul_le_mul_left _ (sum_le_sum fun y _ => trace_rank P E N y)) _)) _

end Erdos917.ColumnElim
