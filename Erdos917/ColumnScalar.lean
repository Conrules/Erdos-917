import Erdos917.ColumnUnits

/-!
# Scalar certificates of independent target positions
-/

namespace Erdos917.ColumnElim
open Finset Module Submodule
open scoped Classical

variable {X Y J D F : Type*}
  [AddCommGroup D] [Module ℚ D] [FiniteDimensional ℚ D]
  [AddCommGroup F] [Module ℚ F] [FiniteDimensional ℚ F]
  {N A : Y → Finset X} {P : Finset Y} {a : Y → X → D} {b : Y → X → F}

/-- A row function plus a linear form at each column and a single
linear form on the error vectors isolate the chosen position. -/
def Isolate (P : Finset Y) (N : Y → Finset X) (a : Y → X → D) (b : Y → X → F)
    (y : Y) (x : X) : Prop :=
  ∃ (c : X → ℚ) (l : Y → D →ₗ[ℚ] ℚ) (z : F →ₗ[ℚ] ℚ),
    ∀ w ∈ P, ∀ v ∈ N w, unitAt (w, v) (y, x) - c v - l w (a w v) = z (b w v)

omit [FiniteDimensional ℚ D] [FiniteDimensional ℚ F] in
theorem scalar_at (h : ∀ y ∈ P, ∀ x ∈ A y, Isolate P N a b y x) (i : Y × X) :
    ∃ (c : X → ℚ) (l : Y → D →ₗ[ℚ] ℚ) (z : F →ₗ[ℚ] ℚ),
      ∀ w ∈ P, ∀ v ∈ N w, target P A w v i - c v - l w (a w v) = z (b w v) := by
  rcases i with ⟨y,x⟩
  by_cases yes : y ∈ P ∧ x ∈ A y
  · obtain ⟨c, l, z, eq⟩ := h y yes.1 x yes.2
    refine ⟨c, l, z, ?_⟩
    intro w hw v hv
    have same : target P A w v (y,x) = unitAt (w,v) (y,x) := by
      by_cases av : v ∈ A w
      · rw [target_in hw av]
      · have ne : (y,x) ≠ (w,v) := by
          rintro ⟨⟩
          exact av yes.2
        simp only [target, av, and_false, if_false, Pi.zero_apply, unit_value, if_neg ne]
    rw [same]
    exact eq w hw v hv
  · refine ⟨0, 0, 0, ?_⟩
    intro w hw v _
    by_cases av : v ∈ A w
    · have ne : (y,x) ≠ (w,v) := by
        rintro ⟨⟩
        exact yes ⟨hw,av⟩
      rw [target_in hw av, unit_value, if_neg ne]
      simp
    · simp [target, av]

/-- Only dimensions of error vectors actually used by the representation
are counted. -/
noncomputable def errorSpace (b : Y → X → F) : Submodule ℚ F :=
  span ℚ (Set.range (fun i : Y × X => b i.1 i.2))

omit [FiniteDimensional ℚ D] in
theorem assemble (h : ∀ y ∈ P, ∀ x ∈ A y, Isolate P N a b y x) :
    ∃ B : Submodule ℚ (Y × X → ℚ), finrank ℚ B ≤ finrank ℚ (errorSpace b) ∧
      ∃ c L, Display P N A a (target P A) B c L := by
  choose c l z eq using scalar_at h
  let g : F →ₗ[ℚ] (Y × X → ℚ) := LinearMap.pi z
  let L : Y → D →ₗ[ℚ] (Y × X → ℚ) := fun y => LinearMap.pi fun i => l i y
  let C : X → Y × X → ℚ := fun x i => c i x
  refine ⟨(errorSpace b).map g, finrank_map_le _ _, C, L, ?_, ?_⟩
  · intro y _ x _ hx
    simp [target, hx]
  · intro y hy x hx
    have e : target P A y x - C x - L y (a y x) = g (b y x) := by
      funext i
      exact eq i y hy x hx
    rw [e]
    exact mem_map_of_mem (subset_span ⟨(y,x),rfl⟩)

end Erdos917.ColumnElim
