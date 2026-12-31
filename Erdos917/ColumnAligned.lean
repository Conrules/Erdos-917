import Erdos917.ColumnCorrect

/-!
# When the unexceptional columns stay on the same side of each cut
-/

namespace Erdos917.ColumnElim
open Finset Module Submodule
open scoped Classical

variable {X Y I J : Type*} {P : I → Finset X} {N : Y → Finset X}
  {Q : Finset Y} {E : Y → Finset I}
  {i : I} {y : Y} {x : X} {L : X → Prop} {R : Y → Prop}

/-- The unexceptional columns are on a common side of this cut. -/
def Aligned (E : Y → Finset I) (Q : Finset Y) (i : I) (R : Y → Prop) : Prop :=
  ∀ w ∈ Q, i ∉ E w → ∀ z ∈ Q, i ∉ E z → (R w ↔ R z)

theorem Aligned.corrects (h : Aligned E Q i R) :
    Corrects P E N Q (fun _ _ => (0 : ℚ)) i R := by
  have choice : ∃ r : ℚ, ∀ w ∈ Q, i ∉ E w → r = bit (R w) := by
    by_cases use : ∃ w ∈ Q, i ∉ E w
    · obtain ⟨w, hw, ew⟩ := use
      exact ⟨bit (R w), fun z hz ez => congrArg bit (propext (h w hw ew z hz ez))⟩
    · exact ⟨0, fun w hw ew => (use ⟨w, hw, ew⟩).elim⟩
  obtain ⟨r, same⟩ := choice
  refine ⟨fun _ => r, fun v => bit (v ∈ P i) * r, 0, same, ?_⟩
  intros
  simp

theorem Cut.align (cut : Cut N (P i) Q y x L R)
    (meet : ∀ w ∈ Q, i ∉ E w → ∀ z ∈ Q, i ∉ E z →
      ∃ v ∈ P i, v ≠ x ∧ v ∈ N w ∧ v ∈ N z) :
    Aligned E Q i R := by
  intro w hw ew z hz ez
  obtain ⟨v, hv, ne, vw, vz⟩ := meet w hw ew z hz ez
  exact (cut.agree v hv w hw vw (.inl ne)).symm.trans
    (cut.agree v hv z hz vz (.inl ne))

theorem zero_cost (X Y : Type*) :
    finrank ℚ (errorSpace (fun (_ : Y) (_ : X) => (0 : ℚ))) = 0 := by
  have eq : errorSpace (fun (_ : Y) (_ : X) => (0 : ℚ)) = ⊥ := by
    apply bot_unique
    rw [errorSpace, span_le]
    rintro _ ⟨i, rfl⟩
    exact Submodule.zero_mem _
  rw [eq, finrank_bot]

variable [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
  {M : Y → Finset X} {U : J → Finset Y} {m : ℕ}

theorem aligned_count
    (cert : ∀ y, ∀ x ∈ M y, ∃ i j L R,
      Cut N (P i) (U j) y x L R ∧ Aligned E (U j) i R)
    (p : PrivateBound (fun j => (U j : Set Y)) m) (k : ℕ) :
    k * (∑ y, (M y).card) ≤
      k * ((k+1) * (∑ y, (E y).card) + Fintype.card X * m) +
      2 * (Fintype.card J * Fintype.card X) := by
  have h : ∀ y, ∀ x ∈ M y, ∃ i j L R,
      Cut N (P i) (U j) y x L R ∧ Corrects P E N (U j) (fun _ _ => (0 : ℚ)) i R := by
    intro y x hx
    obtain ⟨i, j, L, R, cut, align⟩ := cert y x hx
    exact ⟨i, j, L, R, cut, align.corrects⟩
  have bound := bridge_count (Z := fun _ _ _ => (0 : ℚ)) h p k
  simpa only [zero_cost, sum_const_zero, mul_zero, zero_add] using bound

end Erdos917.ColumnElim
