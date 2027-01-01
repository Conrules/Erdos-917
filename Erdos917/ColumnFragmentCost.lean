import Erdos917.ColumnCutRows

/-!
# A bound in terms of the rows reached by each pair of witnesses
-/

namespace Erdos917.ColumnElim
open Finset Module Submodule
open scoped Classical

variable {X Y I J : Type*} {N A M W : Y → Finset X} {U : Finset X}
  {P : I → Finset X} {Q : Finset Y} {D : J → Finset Y}
  {i : I} {j : J} {y : Y} {x : X} {L : X → Prop} {R : Y → Prop}
  {h k m n : ℕ}
  [Fintype X] [Fintype Y] [Fintype I] [Fintype J]

omit [Fintype X] [Fintype Y] [Fintype I] [Fintype J] in
theorem fragment_charge (mn : ∀ y, M y ⊆ N y)
    (P : I → Finset X) (i : I) (Q : Finset Y) (k : ℕ) :
    k*fragments N (thick P M (k+1)) (P i) Q ≤
      (hitRows M (P i) Q).card-(k+1) := by
  apply fragments_use mn
  intro y _ yes
  obtain ⟨x,hx⟩ := yes
  obtain ⟨pos,mem⟩ := mem_inter.mp hx
  exact thick_size pos mem

omit [Fintype X] [Fintype Y] in
theorem fragment_cost (mn : ∀ y, M y ⊆ N y)
    (P : I → Finset X) (D : J → Finset Y) (k : ℕ) :
    k*(∑ j, ∑ i, fragments N (thick P M (k+1)) (P i) (D j)) ≤
      ∑ j, ∑ i, ((hitRows M (P i) (D j)).card-(k+1)) := by
  rw [mul_sum]
  apply sum_le_sum
  intro j _
  rw [mul_sum]
  exact sum_le_sum fun i _ => fragment_charge mn P i (D j) k

theorem excess_count (cert : ∀ y, ∀ x ∈ M y, ∃ i j L R, Cut N (P i) (D j) y x L R)
    (pl : PrivateBound (fun i => (P i : Set X)) n)
    (pr : PrivateBound (fun j => (D j : Set Y)) m) (h k : ℕ) :
    k*(h*(∑ y, (M y).card)) ≤
      k*(h*(Fintype.card Y*(2*(k+1)*n) + Fintype.card X * (2*(h+1)*m))) +
      (h+1)*(∑ j, ∑ i, ((hitRows M (P i) (D j)).card-(k+1))) := by
  have mn (y : Y) : M y ⊆ N y := by
    intro x hx
    obtain ⟨_,_,_,_,c⟩ := cert y x hx
    exact c.edge
  refine (Nat.mul_le_mul_left k (thick_count cert pl pr h (k+1))).trans ?_
  rw [Nat.mul_add k _ ((h+1)*_),mul_left_comm k (h+1)]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (fragment_cost mn P D k)) _

end Erdos917.ColumnElim
