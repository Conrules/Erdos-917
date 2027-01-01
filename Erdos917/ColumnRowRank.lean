import Erdos917.ColumnRowSpace

/-!
# The cost of isolating positions with row functions and one shared error space
-/

namespace Erdos917.ColumnElim
open Finset Module Submodule
open scoped Classical

variable {X Y I J : Type*} {N A M W : Y → Finset X} {U : Finset X}
  {P : I → Finset X} {Q : Finset Y} {D : J → Finset Y}
  {i : I} {j : J} {y : Y} {x : X} {L : X → Prop} {R : Y → Prop}
  {h k m n : ℕ}
  [Fintype X] [Fintype Y]
  {F : Type*} [AddCommGroup F] [Module ℚ F] [FiniteDimensional ℚ F]
  {b : Y → X → F} {Z : J → Y → X → F}

theorem pure_row_rank (sub : ∀ y ∈ Q, A y ⊆ N y)
    (large : ∀ y ∈ Q, ∀ x ∈ A y, h+1 ≤ (rowAt Q N x).card)
    (cert : ∀ y ∈ Q, ∀ x ∈ A y, Isolate Q N (fun _ _ => (0 : ℚ)) b y x) :
    h*(∑ y ∈ Q, (A y).card) ≤ (h+1)*finrank ℚ (errorSpace b) := by
  obtain ⟨B,cost,c,L,rep⟩ := assemble cert
  refine le_trans ?_ (Nat.mul_le_mul_left _ cost)
  refine row_space (c := c) sub ?_ rep.support large (target_free Q A A fun _ => Subset.refl _)
  intro y hy x hx
  simpa only [map_zero,sub_zero] using rep.eq y hy x hx

omit [Fintype X] [Fintype Y] [FiniteDimensional ℚ F] in
theorem Cut.pure_row (cut : Cut N U Q y x L R)
    (c : ℚ) (z : F →ₗ[ℚ] ℚ)
    (val : ∀ w ∈ Q, ∀ v ∈ N w,
      z (b w v) = bit (v ∈ U) * (c-bit (R w))) :
    Isolate Q N (fun _ _ => (0 : ℚ)) b y x := by
  refine ⟨fun v => bit (v ∈ U)*(bit (L v)-c),0,z,?_⟩
  intro w hw v hv
  rw [cut.delta hw hv,val w hw v hv]
  simp only [map_zero,sub_zero]
  ring

end Erdos917.ColumnElim
