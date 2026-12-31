import Erdos917.GradeLong
import Erdos917.GradeSample

/-!
# Requiring a price bound when choosing the witness
-/

namespace Erdos917.ColumnElim
open Finset Module Submodule
open scoped Classical

variable {X Y I J : Type*} {P : I → Finset X} {Q : J → Finset Y}
  {N M : Y → Finset X} {k H t m n l h B H₁ : ℕ} {r : X → ℕ} {u : Y → ℕ} {v w : Y → X → ℕ} {z : J → ℕ}
  [Fintype X]

/-- Each selected position has an affordable bridge cut and a visible
representative distinct from its row. -/
noncomputable def paid (v : Y → X → ℕ) (z : J → ℕ) (Q : J → Finset Y) (N M : Y → Finset X)
    (R : ∀ i, Slots (P i) r H k) (t : ℕ) (s : Fin k) (y : Y) :=
  (M y ∩ window r t).filter fun x => ∃ i j L Z, v y x ≤ z j ∧ Cut N (P i) (Q j) y x L Z ∧
    ∃ z ∈ (R i).pick s, z ∈ window r t ∧ z ≠ x

theorem mem_paid {s : Fin k} {R : ∀ i, Slots (P i) r H k} {y : Y} {x : X} :
    x ∈ paid v z Q N M R t s y ↔ x ∈ M y ∩ window r t ∧
      ∃ i j L Z, v y x ≤ z j ∧ Cut N (P i) (Q j) y x L Z ∧
        ∃ z ∈ (R i).pick s, z ∈ window r t ∧ z ≠ x :=
  mem_filter

theorem paid_many
    (cert : ∀ y, ∀ x ∈ M y, ∃ i j L Z, v y x ≤ z j ∧ Cut N (P i) (Q j) y x L Z)
    (R : ∀ i, Slots (P i) r H k) (ht : t < H) {y : Y} {x : X}
    (hx : x ∈ (M y ∩ window r t) \ short (fun i => (P i : Set X)) (window r t) k) :
    k-1 ≤ (univ.filter fun s => x ∈ paid v z Q N M R t s y).card := by
  have xg := (mem_sdiff.mp hx).1
  obtain ⟨i,j,L,Z,vz,cut⟩ := cert y x (mem_inter.mp xg).1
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
  exact mem_filter.mpr ⟨mem_univ _,mem_filter.mpr ⟨xg,i,j,L,Z,vz,cut,(mem_filter.mp hs).2⟩⟩


end Erdos917.ColumnElim
