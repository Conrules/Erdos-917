import Erdos917.ColumnAligned

/-!
# One set of representatives valid at every row threshold
-/

namespace Erdos917.ColumnElim
open Finset Module Submodule
open scoped Classical

variable {X Y I J : Type*} {P : I → Finset X} {Q : J → Finset Y}
  {N M : Y → Finset X} {k H t m n l h v : ℕ} {r : X → ℕ} {u w : Y → ℕ}

/-- Rows of weight strictly greater than t. -/
noncomputable def window [Fintype X] (r : X → ℕ) (t : ℕ) : Finset X :=
  univ.filter fun x => t < r x

theorem in_window [Fintype X] {x : X} : x ∈ window r t ↔ t < r x := by simp [window]

/-- Empty slots are permitted if no threshold under consideration
leaves k representatives. Otherwise the same k distinct choices work
at every threshold where they are needed. -/
structure Slots [Fintype X] (P : Finset X) (r : X → ℕ) (H k : ℕ) where
  pick : Fin k → Finset X
  sub : ∀ s, pick s ⊆ P
  size : ∀ s, (pick s).card ≤ 1
  sep : ∀ s z, ∀ x ∈ pick s, x ∈ pick z → s = z
  ready : ∀ t < H, k ≤ (window r t ∩ P).card → ∀ s, ∃ x ∈ pick s, x ∈ window r t

variable [Fintype X]

theorem make_slots (P : Finset X) (r : X → ℕ) (H k : ℕ) :
    Nonempty (Slots P r H k) := by
  let F := (range H).filter fun t => k ≤ (window r t ∩ P).card
  by_cases hf : F.Nonempty
  · let T := window r (F.max' hf) ∩ P
    have kT : k ≤ T.card := (mem_filter.mp (F.max'_mem hf)).2
    have le : Fintype.card (Fin k) ≤ Fintype.card T := by simpa using kT
    obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le le
    refine ⟨⟨fun s => {(g s).val}, ?_, by simp, ?_, ?_⟩⟩
    · exact fun s => singleton_subset_iff.mpr (mem_inter.mp (g s).property).2
    · intro s z x xs xz
      exact g.injective (Subtype.ext ((mem_singleton.mp xs).symm.trans (mem_singleton.mp xz)))
    · intro t ht b s
      have small : t ≤ F.max' hf := F.le_max' t (mem_filter.mpr ⟨mem_range.mpr ht,b⟩)
      exact ⟨_, mem_singleton_self _, in_window.mpr
        (lt_of_le_of_lt small (in_window.mp (mem_inter.mp (g s).property).1))⟩
  · refine ⟨⟨fun _ => ∅, by simp, by simp, by simp, ?_⟩⟩
    intro t ht b
    exact (hf ⟨t, mem_filter.mpr ⟨mem_range.mpr ht,b⟩⟩).elim

theorem Slots.available {T : Finset X} (R : Slots T r H k) (ht : t < H)
    (many : k ≤ (window r t ∩ T).card) (x : X) :
    k-1 ≤ (univ.filter fun s => ∃ z ∈ R.pick s, z ∈ window r t ∧ z ≠ x).card := by
  let B := univ.filter fun s => x ∈ R.pick s
  have few : B.card ≤ 1 := card_le_one.mpr fun s hs z hz =>
    R.sep s z x (mem_filter.mp hs).2 (mem_filter.mp hz).2
  have e : (univ \ B).card + B.card = k := by
    rw [card_sdiff_add_card_eq_card (subset_univ _), card_univ, Fintype.card_fin]
  refine (show k-1 ≤ (univ \ B).card by omega).trans (card_le_card ?_)
  intro s hs
  obtain ⟨z, hz, zw⟩ := R.ready t ht many s
  refine mem_filter.mpr ⟨mem_univ _,z,hz,zw,?_⟩
  intro eq
  exact (mem_sdiff.mp hs).2 (mem_filter.mpr ⟨mem_univ _, eq ▸ hz⟩)


end Erdos917.ColumnElim
