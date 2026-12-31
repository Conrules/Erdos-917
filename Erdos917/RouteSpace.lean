import Erdos917.ColumnCorrect

/-!
# A correction space supported only on failed links
-/

namespace Erdos917.ColumnElim
open Finset Module Submodule
open scoped Classical

variable {X Y I J C : Type*} {N M : Y → Finset X}
  {P : I → Finset X} {Q : J → Finset Y} {E : Y → Finset I}
  {x : X} {y : Y} {i : I} {j : J} {L : X → Prop} {R : Y → Prop}
  {D : J → Finset (I × C)} {u : I × C → Y → ℚ} {m : ℕ}

/-- The weights can depend on the left witness and the column.
Only the active coordinates for a right witness are charged. -/
noncomputable def linkVec (P : I → Finset X) (u : I × C → Y → ℚ)
    (D : Finset (I × C)) (y : Y) (x : X) : I × C → ℚ :=
  fun t => bit (t ∈ D) * (bit (x ∈ P t.1) * u t y)

theorem link_rank [Fintype I] [Fintype C] (P : I → Finset X)
    (u : I × C → Y → ℚ) (D : Finset (I × C)) :
    finrank ℚ (errorSpace (linkVec P u D)) ≤ D.card := by
  refine (finrank_mono ?_).trans (rows_bound unitAt D)
  rw [errorSpace, span_le]
  rintro _ ⟨⟨y,x⟩,rfl⟩
  let v := linkVec P u D y x
  have eq : v = ∑ a ∈ D, v a • unitAt a := by
    funext a
    by_cases h : a ∈ D
    · simp [sum_apply,unitAt,h]
    have zero : v a = 0 := by simp only [v,linkVec,bit_false h,zero_mul]
    simp [sum_apply,unitAt,h,zero]
  change v ∈ rows unitAt D
  rw [eq]
  exact (rows unitAt D).sum_mem fun a ha => Submodule.smul_mem _ _ (row_mem ha)

variable [Fintype C]

/-- Except for columns charged to E, a cut value is the value at
a fixed point plus the increments along its route. -/
def Routes (E : Y → Finset I) (Q : Finset Y) (D : Finset (I × C))
    (u : I × C → Y → ℚ) (i : I) (R : Y → Prop) : Prop :=
  ∃ (a : ℚ) (z : C → ℚ), (∀ c, (i,c) ∉ D → z c = 0) ∧
    ∀ w ∈ Q, i ∉ E w → bit (R w) = a + ∑ c, z c * u (i,c) w

theorem Routes.corrects (h : Routes E (Q j) (D j) u i R) (P : I → Finset X) :
    Corrects P E N (Q j) (linkVec P u (D j)) i R := by
  obtain ⟨a,z,zero,ok⟩ := h
  let g (w : Y) := a + ∑ c, z c * u (i,c) w
  let f : (I × C → ℚ) →ₗ[ℚ] ℚ :=
    ∑ c, (-z c) • (LinearMap.proj (i,c))
  refine ⟨g,fun v => bit (v ∈ P i)*a,f,fun w hw ew => (ok w hw ew).symm,?_⟩
  intro w _ v _
  have vals (c : C) :
      ((-z c) • (LinearMap.proj (i,c) : (I × C → ℚ) →ₗ[ℚ] ℚ))
         (linkVec P u (D j) w v) = -(bit (v ∈ P i) * (z c * u (i,c) w)) := by
    change -z c * (bit ((i,c) ∈ D j) * (bit (v ∈ P i) * u (i,c) w)) = _
    by_cases yes : (i,c) ∈ D j
    · rw [bit_true yes]
      ring
    rw [zero c yes]
    ring
  unfold f g
  rw [LinearMap.sum_apply]
  simp_rw [vals]
  rw [sum_neg_distrib,← mul_sum]
  ring


end Erdos917.ColumnElim
