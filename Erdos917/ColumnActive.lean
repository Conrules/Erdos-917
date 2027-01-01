import Erdos917.ColumnRowLaw
import Erdos917.RouteSpace

/-!
# A representation only on the columns with an active entry
-/

namespace Erdos917.ColumnElim
open Finset Module Submodule
open scoped Classical

variable {X Y I J : Type*} {N A M W : Y → Finset X} {U : Finset X}
  {P : I → Finset X} {Q : Finset Y} {D : J → Finset Y}
  {i : I} {j : J} {y : Y} {x : X} {L : X → Prop} {R : Y → Prop}
  {h k m n : ℕ}
  {C : Type*} [Fintype C] {S : Finset (I × C)} {u : I × C → Y → ℚ}
  {E : J → Finset (I × C)} {V : J → I × C → Y → ℚ}

/-- Only columns that meet the selected row set require a formula.
The family of basis functions may depend on the right witness. -/
def ActiveRoutes (N : Y → Finset X) (U : Finset X) (Q : Finset Y)
    (S : Finset (I × C)) (u : I × C → Y → ℚ) (i : I) (R : Y → Prop) : Prop :=
  ∃ (a : ℚ) (z : C → ℚ), (∀ c, (i,c) ∉ S → z c = 0) ∧
    ∀ w ∈ Q, (N w ∩ U).Nonempty → bit (R w) = a + ∑ c, z c * u (i,c) w

theorem ActiveRoutes.isolated (t : ActiveRoutes N (P i) Q S u i R)
    (cut : Cut N (P i) Q y x L R) :
    Isolate Q N (fun _ _ => (0 : ℚ)) (linkVec P u S) y x := by
  obtain ⟨a,z,zero,ok⟩ := t
  let f : (I × C → ℚ) →ₗ[ℚ] ℚ :=
    ∑ c, (-z c) • (LinearMap.proj (i,c))
  apply cut.pure_row a f
  intro w hw v hv
  have vals (c : C) :
      ((-z c) • (LinearMap.proj (i,c) : (I × C → ℚ) →ₗ[ℚ] ℚ))
         (linkVec P u S w v) = -(bit (v ∈ P i) * (z c * u (i,c) w)) := by
    change -z c * (bit ((i,c) ∈ S) * (bit (v ∈ P i) * u (i,c) w)) = _
    by_cases yes : (i,c) ∈ S
    · rw [bit_true yes]
      ring
    rw [zero c yes]
    ring
  unfold f
  rw [LinearMap.sum_apply]
  simp_rw [vals]
  rw [sum_neg_distrib,← mul_sum]
  by_cases yes : v ∈ P i
  · rw [ok w hw ⟨v,mem_inter.mpr ⟨hv,yes⟩⟩]
    ring
  rw [bit_false yes,zero_mul,zero_mul,neg_zero]

variable [Fintype X] [Fintype Y] [Fintype I] [Fintype J]

theorem active_rank (cert : ∀ y, ∀ x ∈ M y, ∃ i j L R, Cut N (P i) (D j) y x L R ∧
      (h+1 ≤ (rowAt (D j) N x).card → ActiveRoutes N (P i) (D j) (E j) (V j) i R)) :
    h*(∑ y, (M y).card) ≤
      h*(∑ x, (sparseAt D N h x).card) +
        (h+1)*(∑ j, finrank ℚ (errorSpace (linkVec P (V j) (E j)))) := by
  apply pure_row_count
  · intro y x hx
    obtain ⟨_,_,_,_,c,_⟩ := cert y x hx
    exact c.edge
  intro y x hx
  obtain ⟨i,j,L,R,c,good⟩ := cert y x hx
  exact ⟨j,c.right,fun many => (good many).isolated c⟩

theorem active_count (cert : ∀ y, ∀ x ∈ M y, ∃ i j L R, Cut N (P i) (D j) y x L R ∧
      (h+1 ≤ (rowAt (D j) N x).card → ActiveRoutes N (P i) (D j) (E j) (V j) i R))
    (p : PrivateBound (fun j => (D j : Set Y)) m) :
    h*(∑ y, (M y).card) ≤
      h*(Fintype.card X * (2*(h+1)*m)) + (h+1)*(∑ j, (E j).card) := by
  exact (active_rank cert).trans (Nat.add_le_add
    (Nat.mul_le_mul_left _ (short_rows_cost N p h))
    (Nat.mul_le_mul_left _ (sum_le_sum fun j _ => link_rank P (V j) (E j))))

end Erdos917.ColumnElim
