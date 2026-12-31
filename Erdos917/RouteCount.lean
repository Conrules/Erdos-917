import Erdos917.RouteSpace
import Erdos917.GradeLaw

/-!
# Counting cuts from the number of uncovered columns and failed links
-/

namespace Erdos917.ColumnElim
open Finset Module Submodule
open scoped Classical

variable {X Y I J C : Type*} {N M : Y → Finset X}
  {P : I → Finset X} {Q : J → Finset Y} {E : Y → Finset I}
  {x : X} {y : Y} {i : I} {j : J} {L : X → Prop} {R : Y → Prop}
  {D : J → Finset (I × C)} {u : I × C → Y → ℚ} {m : ℕ}
  [Fintype X] [Fintype Y] [Fintype I] [Fintype J] [Fintype C]

theorem route_count (cert : ∀ y, ∀ x ∈ M y, ∃ i j L R,
      Cut N (P i) (Q j) y x L R ∧ Routes E (Q j) (D j) u i R)
    (p : PrivateBound (fun j => (Q j : Set Y)) m) (k : ℕ) :
    k * (∑ y, (M y).card) ≤
      k * ((k+1) * (∑ y, (E y).card) + Fintype.card X * m) +
      2 * ((k+1) * (∑ j, (D j).card) + Fintype.card J * Fintype.card X) := by
  let z (j : J) := linkVec P u (D j)
  have h : ∀ y, ∀ x ∈ M y, ∃ i j L R,
      Cut N (P i) (Q j) y x L R ∧ Corrects P E N (Q j) (z j) i R := by
    intro y x hx
    obtain ⟨i,j,L,R,c,v⟩ := cert y x hx
    exact ⟨i,j,L,R,c,v.corrects P⟩
  refine (bridge_count h p k).trans ?_
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add_right
    (Nat.mul_le_mul_left _ (sum_le_sum fun j _ => link_rank P u (D j))) _)) _

theorem route_square (cert : ∀ y, ∀ x ∈ M y, ∃ i j L R,
      Cut N (P i) (Q j) y x L R ∧ Routes E (Q j) (D j) u i R)
    (p : PrivateBound (fun j => (Q j : Set Y)) m) {l h : ℕ} (hh : 1 ≤ h) (hl : 1 ≤ l) :
    (h-1) * (l * ∑ y, (M y).card)^2 ≤
      (l*(∑ y, (E y).card) + ∑ y, (M y).card) *
      (charges l h m (Fintype.card X) (Fintype.card J) (∑ j, (D j).card) +
        (h-1)*((l+1)*∑ y, (M y).card)) := by
  have sub : ∀ y, M y ⊆ N y := by
    intro y x hx
    obtain ⟨i, j, L, R, c, _⟩ := cert y x hx
    exact c.edge
  let z (j : J) := linkVec P u (D j)
  have hx : ∀ y, ∀ x ∈ M y, ∃ j, y ∈ Q j ∧
      Isolate (Q j) N (traceVec P E) (z j) y x := by
    intro y x hx
    obtain ⟨i,j,L,R,c,v⟩ := cert y x hx
    exact ⟨j,c.right,(v.corrects P).isolates c⟩
  apply (graded_count sub p hx hh hl).trans
  apply Nat.mul_le_mul
  · exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (sum_le_sum fun y _ => trace_rank P E M y)) _
  · apply Nat.add_le_add_right
    unfold charges
    exact Nat.add_le_add_left (Nat.add_le_add_right (Nat.mul_le_mul_left _
      (sum_le_sum fun j _ => link_rank P u (D j))) _) _


end Erdos917.ColumnElim
