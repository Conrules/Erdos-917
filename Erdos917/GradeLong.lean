import Erdos917.GradeSlots

/-!
# How many choices keep a certified position
-/

namespace Erdos917.ColumnElim
open Finset Module Submodule
open scoped Classical

variable {X Y I J : Type*} {P : I → Finset X} {Q : J → Finset Y}
  {N M : Y → Finset X} {k H t m n l h v : ℕ} {r : X → ℕ} {u w : Y → ℕ}
  [Fintype X]

/-- Each selected position has a bridge cut and a visible
representative distinct from its row. -/
noncomputable def kept (Q : J → Finset Y) (N M : Y → Finset X)
    (R : ∀ i, Slots (P i) r H k) (t : ℕ) (s : Fin k) (y : Y) :=
  (M y ∩ window r t).filter fun x => ∃ i j L Z, Cut N (P i) (Q j) y x L Z ∧
    ∃ z ∈ (R i).pick s, z ∈ window r t ∧ z ≠ x

theorem mem_kept {s : Fin k} {R : ∀ i, Slots (P i) r H k} {y : Y} {x : X} :
    x ∈ kept Q N M R t s y ↔ x ∈ M y ∩ window r t ∧
      ∃ i j L Z, Cut N (P i) (Q j) y x L Z ∧
        ∃ z ∈ (R i).pick s, z ∈ window r t ∧ z ≠ x :=
  mem_filter

theorem kept_many
    (cert : ∀ y, ∀ x ∈ M y, ∃ i j L Z, Cut N (P i) (Q j) y x L Z)
    (R : ∀ i, Slots (P i) r H k) (ht : t < H) {y : Y} {x : X}
    (hx : x ∈ (M y ∩ window r t) \ short (fun i => (P i : Set X)) (window r t) k) :
    k-1 ≤ (univ.filter fun s => x ∈ kept Q N M R t s y).card := by
  have xg := (mem_sdiff.mp hx).1
  obtain ⟨i,j,L,Z,cut⟩ := cert y x (mem_inter.mp xg).1
  have many : k ≤ (window r t ∩ P i).card := by
    apply Nat.le_of_not_gt
    intro b
    apply (mem_sdiff.mp hx).2
    refine mem_filter.mpr ⟨(mem_inter.mp xg).2,i,cut.left,?_⟩
    refine lt_of_le_of_lt (card_le_card ?_) b
    intro z hz
    simp only [mem_filter, Finset.mem_coe] at hz
    exact mem_inter.mpr hz
  apply ((R i).available ht many x).trans
  apply card_le_card
  intro s hs
  exact mem_filter.mpr ⟨mem_univ _,mem_filter.mpr ⟨xg,i,j,L,Z,cut,(mem_filter.mp hs).2⟩⟩

theorem kept_total
    (cert : ∀ y, ∀ x ∈ M y, ∃ i j L Z, Cut N (P i) (Q j) y x L Z)
    (p : PrivateBound (fun i => (P i : Set X)) n)
    (R : ∀ i, Slots (P i) r H k) (ht : t < H) (y : Y) :
    (k-1) * (M y ∩ window r t).card ≤ (k-1) * (2*k*n) +
      ∑ s, (kept Q N M R t s y).card := by
  let B := short (fun i => (P i : Set X)) (window r t) k
  let X0 := (M y ∩ window r t) \ B
  have cc : (M y ∩ window r t).card ≤ 2*k*n + X0.card := by
    rw [Nat.add_comm]
    exact card_le_card_sdiff_add_card.trans (Nat.add_le_add_left (p.short_card _ _) _)
  apply (Nat.mul_le_mul_left (k-1) cc).trans
  rw [Nat.mul_add]
  apply Nat.add_le_add_left
  have a := sum_le_sum (s := X0) fun x hx => kept_many cert R ht (x := x) (y := y) hx
  rw [sum_const, smul_eq_mul, Nat.mul_comm] at a
  apply a.trans
  simp only [card_filter]
  rw [sum_comm]
  apply sum_le_sum
  intro s _
  rw [← card_filter]
  exact card_le_card fun x hx => (mem_filter.mp hx).2


end Erdos917.ColumnElim
