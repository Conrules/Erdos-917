import Erdos917.GradeWindow
import Erdos917.GradeLong
import Erdos917.GradeSample
import Erdos917.GradeCut

/-!
# Charging the marks kept at one threshold
-/

namespace Erdos917.ColumnElim
open Finset Module Submodule
open scoped Classical

variable {X Y I J : Type*} {P : I → Finset X} {Q : J → Finset Y}
  {N M : Y → Finset X} {k H t m n l h v : ℕ} {r : X → ℕ} {u w : Y → ℕ}
  [Fintype X] [Fintype Y] [Fintype I]
  {R : ∀ i, Slots (P i) r H k}
  [Fintype J]

/-- The part of the charge that is proportional to the number of rows. -/
def perRow (l h m j : ℕ) := (h-1)*(l*(l*l*(2*h*m))) + j*(h*l)

theorem charge_rows (l h m j a : ℕ) : charges l h m a j 0 = perRow l h m j * a := by
  unfold charges perRow
  ring

omit [Fintype Y] [Fintype J] in
theorem slot_align {x : X} {i : I} {j : J} {y : Y} {L : X → Prop} {Z : Y → Prop}
    (s : Fin k) (cut : Cut N (P i) (Q j) y x L Z)
    (pick : ∃ z ∈ (R i).pick s, z ∈ window r t ∧ z ≠ x) :
    Aligned (missedAt N R t s) (Q j) i Z := by
  obtain ⟨z,hz,zw,ne⟩ := pick
  have hit (w : Y) (good : i ∉ missedAt N R t s w) : z ∈ N w :=
    Classical.byContradiction fun hn => good (mem_filter.mpr ⟨mem_univ _,z,hz,zw,hn⟩)
  apply cut.align
  exact fun _ _ a _ _ b => ⟨z,(R i).sub s hz,ne,hit _ a,hit _ b⟩

theorem kept_charge
    (R : ∀ i, Slots (P i) r H k) (N M : Y → Finset X) (t : ℕ) (s : Fin k)
    (p : PrivateBound (fun j => (Q j : Set Y)) m) (hh : 1 ≤ h) (hl : 1 ≤ l)
    (slope : ∀ y, w y + (u y)^2 + v^2*(l+1) ≤ 2*u y*v*l) :
    (h-1) * (∑ y, w y * (kept Q N M R t s y).card) ≤
      (h-1) * l * (∑ y, (u y)^2 * (missedAt N R t s y).card) +
      v^2 * (perRow l h m (Fintype.card J) * (window r t).card) := by
  let S := window r t
  let A := kept Q N M R t s
  have view : ∀ y, ∀ x ∈ sliceRows S (A y), ∃ i j L Z,
      Cut (fun b => sliceRows S (N b)) (sliceRows S (P i)) (Q j) y x L Z ∧
        Aligned (missedAt N R t s) (Q j) i Z := by
    intro y x hx
    obtain ⟨i,j,L,Z,cut,pick⟩ := (mem_kept.mp (slice_mem.mp hx)).2
    exact ⟨i,j,_,Z,cut.slice,slot_align s cut pick⟩
  have same (y : Y) : (sliceRows S (A y)).card = (A y).card := by
    rw [slice_card, inter_eq_left.mpr]
    exact fun x hx => (mem_inter.mp (mem_kept.mp hx).1).2
  have b := graded_aligned view p hh hl slope
  simp only [same, Fintype.card_coe, charge_rows] at b
  exact b


end Erdos917.ColumnElim
