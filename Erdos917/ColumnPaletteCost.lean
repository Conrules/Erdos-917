import Erdos917.ColumnPalette

/-!
# The total number of additional column labels over all left witnesses
-/

namespace Erdos917.ColumnElim
open Finset Module Submodule
open scoped Classical

variable {X Y I J : Type*} {N A M W : Y → Finset X} {U : Finset X}
  {P : I → Finset X} {Q : Finset Y} {D : J → Finset Y}
  {i : I} {j : J} {y : Y} {x : X} {L : X → Prop} {R : Y → Prop}
  {h k m n : ℕ}
  {C : Type*} {g : Y → C} {F : I → Y → C} {S : Finset C}
  [Fintype I]

noncomputable def palette (N : Y → Finset X) (P : I → Finset X)
    (Q : Finset Y) (F : I → Y → C) : Finset (I × C) :=
  univ.biUnion fun i => (billed (activeColors N (P i) Q (F i))).image (Prod.mk i)

theorem palette_size (N : Y → Finset X) (P : I → Finset X) (Q : Finset Y)
    (F : I → Y → C) :
    (palette N P Q F).card ≤ ∑ i, ((activeColors N (P i) Q (F i)).card-1) := by
  unfold palette
  refine card_biUnion_le.trans (sum_le_sum ?_)
  intro i _
  rw [← billed_size]
  exact card_image_le

noncomputable def paletteBasis (F : I → Y → C) (t : I × C) (y : Y) :=
  bit (t.2 = F t.1 y)

variable [Fintype C]

theorem ConstantOnColors.active (ok : ConstantOnColors N (P i) Q (F i) R) :
    ActiveRoutes N (P i) Q (palette N P Q F) (paletteBasis F) i R := by
  obtain ⟨a,z,zero,value⟩ := ok.values
  refine ⟨a,z,?_,?_⟩
  · intro c hc
    apply zero c
    intro yes
    exact hc (mem_biUnion.mpr ⟨i,mem_univ _,mem_image.mpr ⟨c,yes,rfl⟩⟩)
  intro w hw hit
  rw [value w hw hit]
  congr 1
  rw [sum_eq_single (F i w)]
  · simp [paletteBasis,bit]
  · intro c _ ne
    exact mul_eq_zero_of_right _ (bit_false ne)
  · exact fun no => (no (mem_univ _)).elim

variable [Fintype X] [Fintype Y] [Fintype J] {label : J → I → Y → C}

theorem palette_count
    (cert : ∀ y, ∀ x ∈ M y, ∃ i j L R, Cut N (P i) (D j) y x L R ∧
      (h+1 ≤ (rowAt (D j) N x).card → ConstantOnColors N (P i) (D j) (label j i) R))
    (p : PrivateBound (fun j => (D j : Set Y)) m) :
    h*(∑ y, (M y).card) ≤ h*(Fintype.card X * (2*(h+1)*m)) +
      (h+1)*(∑ j, ∑ i, ((activeColors N (P i) (D j) (label j i)).card-1)) := by
  refine le_trans (active_count (h := h) (P := P) (N := N)
    (E := fun j => palette N P (D j) (label j))
    (V := fun j => paletteBasis (label j)) ?_ p) ?_
  · intro y x hx
    obtain ⟨i,j,L,R,cut,ok⟩ := cert y x hx
    exact ⟨i,j,L,R,cut,fun high => (ok high).active⟩
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (sum_le_sum fun _ _ => palette_size _ _ _ _)) _

end Erdos917.ColumnElim
