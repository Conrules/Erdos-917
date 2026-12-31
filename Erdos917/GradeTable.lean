import Erdos917.GradeChain
import Erdos917.ColumnTwice

/-!
# Band sizes for a collection of columns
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

def entered (C : ∀ y, Chain l (a y) (N y)) (i : ℕ) : Y → Finset X :=
  fun y => (C y).atLevel i

noncomputable def bands (C : ∀ y, Chain l (a y) (N y)) (i : ℕ) : Y → Finset X :=
  fun y => (C y).band i

noncomputable def volume (P : Finset Y) (R A : Y → Finset X) : ℕ :=
  ∑ y ∈ P, (A y ∩ R y).card

omit [FiniteDimensional ℚ D] in
theorem table_split (C : ∀ y, Chain l (a y) (N y)) (i : ℕ) (y : Y) :
    entered C i y ∪ bands C i y = entered C (i+1) y := (C y).split i

omit [FiniteDimensional ℚ D] in
theorem volume_step (C : ∀ y, Chain l (a y) (N y)) (i : ℕ) (P : Finset Y)
    (A : Y → Finset X) :
    volume P (entered C (i+1)) A =
      volume P (entered C i) A + volume P (bands C i) A := by
  unfold volume
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro y _
  rw [← table_split, inter_union_distrib_left, card_union_of_disjoint]
  exact disjoint_left.mpr fun x u v =>
    (mem_sdiff.mp (mem_inter.mp v).2).2 (mem_inter.mp u).2

omit [FiniteDimensional ℚ D] in
theorem volume_total (C : ∀ y, Chain l (a y) (N y))
    (P : Finset Y) (sub : ∀ y, A y ⊆ N y) :
    ∑ i ∈ range l, volume P (bands C i) A = ∑ y ∈ P, (A y).card := by
  have h (n : ℕ) : ∑ i ∈ range n, volume P (bands C i) A =
      volume P (entered C n) A := by
    induction n with
    | zero => simp [volume, entered, Chain.base]
    | succ i ih => rw [sum_range_succ, ih, volume_step]
  rw [h]
  exact sum_congr rfl fun y _ => by
    simp only [entered, (C y).top, inter_eq_left.mpr (sub y)]

omit [FiniteDimensional ℚ D] in
theorem table_union (C : ∀ y, Chain l (a y) (N y)) (i : ℕ) (P : Finset Y) :
    P.biUnion (entered C i) ∪ P.biUnion (bands C i) =
      P.biUnion (entered C (i+1)) := by
  ext x
  simp only [mem_union, mem_biUnion, ← table_split]
  exact ⟨fun h => h.elim (fun ⟨y, hy, hx⟩ => ⟨y,hy,Or.inl hx⟩)
    (fun ⟨y,hy,hx⟩ => ⟨y,hy,Or.inr hx⟩),
    fun ⟨y,hy,hx⟩ => hx.elim (fun h => Or.inl ⟨y,hy,h⟩) (fun h => Or.inr ⟨y,hy,h⟩)⟩

theorem table_bill (C : ∀ y, Chain l (a y) (N y)) (P : Finset Y)
    (A : Y → Finset X) :
    (∑ i ∈ range l, (i+1) * volume P (bands C i) A) ≤
      l * (∑ y ∈ P, finrank ℚ (rows (a y) (N y))) + ∑ y ∈ P, (N y).card := by
  unfold volume
  simp only [Finset.mul_sum]
  rw [sum_comm, ← sum_add_distrib]
  apply sum_le_sum
  intro y _
  refine le_trans ?_ (C y).bill
  exact sum_le_sum fun _ _ => Nat.mul_le_mul_left _
    (card_le_card inter_subset_right)


end Erdos917.ColumnElim
