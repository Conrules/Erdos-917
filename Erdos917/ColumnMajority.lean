import Mathlib.Tactic.Linarith
import Mathlib.Data.Real.Basic
import Erdos917.ColumnAligned

/-!
# A weighted majority test on just one shore
-/

namespace Erdos917.ColumnElim
open Finset Module Submodule
open scoped Classical

variable {X Y I J : Type*} {P : I → Finset X} {N : Y → Finset X}
  {Q : Finset Y} {E : Y → Finset I}
  {i : I} {y : Y} {x : X} {L : X → Prop} {R : Y → Prop}

theorem meet_off (S T D : Finset X) (x : X) (r : X → ℝ) (b : ℝ)
    (pos : ∀ v, 0 ≤ r v) (max : r x ≤ b)
    (majorS : (∑ v ∈ D, r v) + b < 2 * ∑ v ∈ D ∩ S, r v)
    (majorT : (∑ v ∈ D, r v) + b < 2 * ∑ v ∈ D ∩ T, r v) :
    ∃ v ∈ D, v ≠ x ∧ v ∈ S ∧ v ∈ T := by
  by_contra no
  have sub : (D ∩ S) ∩ (D ∩ T) ⊆ {x} := by
    intro v hv
    obtain ⟨e, f⟩ := mem_inter.mp hv
    rcases mem_inter.mp e with ⟨h, s⟩
    apply mem_singleton.mpr
    exact Classical.byContradiction fun ne => no ⟨v, h, ne, s, (mem_inter.mp f).2⟩
  have le := sum_le_sum_of_subset_of_nonneg sub fun v _ _ => pos v
  rw [sum_singleton] at le
  have ss : (D ∩ S) ∪ (D ∩ T) ⊆ D := union_subset inter_subset_left inter_subset_left
  have big := sum_le_sum_of_subset_of_nonneg ss fun v _ _ => pos v
  have eq : (∑ v ∈ (D ∩ S) ∪ (D ∩ T), r v) +
      (∑ v ∈ (D ∩ S) ∩ (D ∩ T), r v) =
      (∑ v ∈ D ∩ S, r v) + ∑ v ∈ D ∩ T, r v := sum_union_inter
  linarith

/-- Mark a left witness if its column weight is at most half the
total plus half an atom. -/
noncomputable def light [Fintype I] (P : I → Finset X) (N : Y → Finset X)
    (r : I → X → ℝ) (b : I → ℝ) (y : Y) : Finset I :=
  univ.filter fun i =>
    2 * (∑ v ∈ P i ∩ N y, r i v) ≤ (∑ v ∈ P i, r i v) + b i

theorem Cut.majority [Fintype I] (cut : Cut N (P i) Q y x L R)
    (r : I → X → ℝ) (b : I → ℝ) (pos : ∀ i v, 0 ≤ r i v)
    (max : ∀ i, ∀ v ∈ P i, r i v ≤ b i) :
    Aligned (light P N r b) Q i R := by
  apply cut.align
  intro w _ ew z _ ez
  have high (s : Y) (hs : i ∉ light P N r b s) :
      (∑ v ∈ P i, r i v) + b i < 2 * ∑ v ∈ P i ∩ N s, r i v :=
    lt_of_not_ge fun h => hs (mem_filter.mpr ⟨mem_univ _, h⟩)
  exact meet_off _ _ _ _ _ _ (pos i) (max i x cut.left) (high w ew) (high z ez)

variable [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
  {M : Y → Finset X} {U : J → Finset Y} {m : ℕ}

theorem majority_count
    (cert : ∀ y, ∀ x ∈ M y, ∃ i j,
      Bridge (box (fun v w => v ∈ N w) (P i : Set X) (U j : Set Y)) x y)
    (r : I → X → ℝ) (b : I → ℝ) (pos : ∀ i v, 0 ≤ r i v)
    (max : ∀ i, ∀ v ∈ P i, r i v ≤ b i)
    (p : PrivateBound (fun j => (U j : Set Y)) m) (k : ℕ) :
    k * (∑ y, (M y).card) ≤
      k * ((k+1) * (∑ y, (light P N r b y).card) + Fintype.card X * m) +
      2 * (Fintype.card J * Fintype.card X) := by
  apply aligned_count (P := P) (N := N) _ p k
  intro y x hx
  obtain ⟨i, j, h⟩ := cert y x hx
  obtain ⟨L, R, cut⟩ := Cut.of_bridge h
  exact ⟨i, j, L, R, cut, cut.majority r b pos max⟩

end Erdos917.ColumnElim
