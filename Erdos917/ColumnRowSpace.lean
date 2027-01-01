import Erdos917.ColumnRowMass

/-!
# Charging a row vector only if every position in the row is marked
-/

namespace Erdos917.ColumnElim
open Finset Module Submodule
open scoped Classical

variable {X Y I J : Type*} {N A M W : Y → Finset X} {U : Finset X}
  {P : I → Finset X} {Q : Finset Y} {D : J → Finset Y}
  {i : I} {j : J} {y : Y} {x : X} {L : X → Prop} {R : Y → Prop}
  {h k m n : ℕ}
  [Fintype X]

variable {V : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
  {B : Submodule ℚ V} {c : X → V} {u : Y → X → V}

theorem row_space (sub : ∀ y ∈ Q, A y ⊆ N y)
    (rep : ∀ y ∈ Q, ∀ x ∈ N y, u y x - c x ∈ B)
    (zero : ∀ y ∈ Q, ∀ x ∈ N y, x ∉ A y → u y x = 0)
    (large : ∀ y ∈ Q, ∀ x ∈ A y, h+1 ≤ (rowAt Q N x).card)
    (free : Free Q A u) :
    h*(∑ y ∈ Q, (A y).card) ≤ (h+1)*finrank ℚ B := by
  let T := paidRows Q A (h+1)
  let D := B ⊔ rows c T
  have big : (∑ y ∈ Q, (A y).card) ≤ finrank ℚ D := by
    apply free
    intro y hy x hx
    have add : u y x - c x ∈ B := rep _ hy _ (sub y hy hx)
    have base : c x ∈ D := by
      by_cases yes : x ∈ T
      · exact (show rows c T ≤ D from le_sup_right) (row_mem yes)
      obtain ⟨z,hz,xz,no⟩ := rowAt_extra (large y hy x hx) yes
      have a := rep z hz x xz
      rw [zero z hz x xz no,zero_sub,neg_mem_iff] at a
      exact (show B ≤ D from le_sup_left) a
    have t : u y x - c x ∈ D := (show B ≤ D from le_sup_left) add
    simpa only [sub_add_cancel] using D.add_mem t base
  have cap : finrank ℚ D ≤ finrank ℚ B + T.card := by
    have l := B.finrank_sup_add_finrank_inf_eq (rows c T)
    unfold D
    exact (Nat.le_add_right _ _).trans (l.le.trans (Nat.add_le_add_left (rows_bound c T) _))
  have p := Nat.mul_le_mul_left (h+1) (big.trans cap)
  rw [Nat.mul_add (h+1),Nat.add_mul h 1,one_mul] at p
  have a : (h+1)*T.card ≤ ∑ y ∈ Q, (A y).card := paidRows_cost Q A (h+1)
  omega

end Erdos917.ColumnElim
