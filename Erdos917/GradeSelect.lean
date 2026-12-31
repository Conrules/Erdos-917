import Erdos917.GradeShort
import Erdos917.ColumnLaw

/-!
# Keeping witnesses whose marks have repeated rows
-/

namespace Erdos917.ColumnElim
open Finset Module Submodule
open scoped Classical

variable {X Y J D : Type*}
  [AddCommGroup D] [Module ℚ D] [FiniteDimensional ℚ D]
  [Fintype X] [Fintype Y] [Fintype J]
  {l h m : ℕ} {Q : J → Finset Y} {A : J → Y → Finset X}
  {N M : Y → Finset X} {a : Y → X → D} {C : ∀ y, Chain l (a y) (N y)}

omit [Fintype X] [Fintype Y] [FiniteDimensional ℚ D] in
theorem bands_unique {i k : ℕ} {y : Y} {x : X}
    (hi : x ∈ bands C i y) (hk : x ∈ bands C k y) : i = k := by
  have mono : Monotone (C y).atLevel :=
    monotone_nat_of_le_succ fun j => ((C y).step j).1
  obtain ⟨xi,ni⟩ := mem_sdiff.mp hi
  obtain ⟨xk,nk⟩ := mem_sdiff.mp hk
  rcases lt_trichotomy i k with lt|eq|lt
  · exact (nk (mono (show i+1 ≤ k from lt) xi)).elim
  · exact eq
  · exact (ni (mono (show k+1 ≤ i from lt) xk)).elim

variable {F : Type*} [AddCommGroup F] [Module ℚ F] [FiniteDimensional ℚ F]
  {b : J → Y → X → F}

/-- Each witness receives every mark it can isolate, provided that
the row appears at least h times in this band. -/
noncomputable def selectMarks (C : ∀ y, Chain l (a y) (N y)) (Q : J → Finset Y)
    (M : Y → Finset X) (b : J → Y → X → F) (h : ℕ) (j : J) (y : Y) : Finset X :=
  (M y).filter fun x => Isolate (Q j) N a (b j) y x ∧
    ∀ i < l, x ∈ bands C i y → y ∉ few Q (bands C i) h x

omit [FiniteDimensional ℚ D] [FiniteDimensional ℚ F] [Fintype J] [Fintype X] in
theorem select_repeated (C : ∀ y, Chain l (a y) (N y)) (Q : J → Finset Y)
    (M : Y → Finset X) (b : J → Y → X → F) (h : ℕ) (j : J) :
    RepeatedBands C (Q j) (selectMarks C Q M b h j) h := by
  intro i hi y hy x hx _
  obtain ⟨ha,hx⟩ := mem_inter.mp hx
  exact Nat.le_of_not_gt fun low => (mem_filter.mp ha).2.2 i hi hx (few_of_short hy hx low)

omit [FiniteDimensional ℚ D] [FiniteDimensional ℚ F] in
theorem select_cover (C : ∀ y, Chain l (a y) (N y))
    (p : PrivateBound (fun j => (Q j : Set Y)) m)
    (cert : ∀ y, ∀ x ∈ M y, ∃ j, y ∈ Q j ∧ Isolate (Q j) N a (b j) y x)
    (h i : ℕ) :
    volume univ (bands C i) M ≤ Fintype.card X * (2*h*m) +
      ∑ j, volume (Q j) (bands C i) (selectMarks C Q M b h j) := by
  apply band_cover p
  intro y x hx good
  obtain ⟨hm,hx⟩ := mem_inter.mp hx
  obtain ⟨j, yj, iso⟩ := cert y x hm
  refine ⟨j,yj,mem_filter.mpr ⟨hm,iso,?_⟩⟩
  intro k _ hk
  exact (bands_unique hx hk) ▸ good

omit [Fintype J] in
theorem select_price (C : ∀ y, Chain l (a y) (N y)) (Q : J → Finset Y)
    (M : Y → Finset X) (b : J → Y → X → F)
    (hh : 1 ≤ h) (hl : 1 ≤ l) (j : J) :
    (h-1) * (∑ i ∈ range l, price l i *
      volume (Q j) (bands C i) (selectMarks C Q M b h j)) ≤
        h*(l*l)*finrank ℚ (errorSpace (b j)) + h*l*Fintype.card X := by
  let T := selectMarks C Q M b h j
  have loc : ∀ y ∈ Q j, ∀ x ∈ T y, Isolate (Q j) N a (b j) y x :=
    fun _ _ _ hx => (mem_filter.mp hx).2.1
  obtain ⟨B, bd, c, L, d⟩ := assemble loc
  have w := d.weighted (target_free (Q j) T) (select_repeated C Q M b h j) hh hl
  exact w.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ bd) _)


end Erdos917.ColumnElim
