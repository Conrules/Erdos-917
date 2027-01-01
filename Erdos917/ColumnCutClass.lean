import Erdos917.ColumnPalette

/-!
# Columns inseparable by any single edge deletion in a witness rectangle
-/

namespace Erdos917.ColumnElim
open Finset Module Submodule
open scoped Classical

variable {X Y I J : Type*} {N A M W : Y → Finset X} {U : Finset X}
  {P : I → Finset X} {Q : Finset Y} {D : J → Finset Y}
  {i : I} {j : J} {y : Y} {x : X} {L : X → Prop} {R : Y → Prop}
  {h k m n : ℕ}

/-- Two columns take the same value on every single-edge cut of this rectangle. -/
def Together (N : Y → Finset X) (U : Finset X) (Q : Finset Y) (y w : Y) : Prop :=
  ∀ a x L R, Cut N U Q a x L R → (R y ↔ R w)

theorem together_self (N : Y → Finset X) (U : Finset X) (Q : Finset Y) (y : Y) :
    Together N U Q y y := fun _ _ _ _ _ => Iff.rfl

theorem Together.symm {w : Y} (a : Together N U Q y w) : Together N U Q w y :=
  fun _ _ _ _ c => (a _ _ _ _ c).symm

theorem Together.trans {w z : Y} (a : Together N U Q y w) (b : Together N U Q w z) :
    Together N U Q y z :=
  fun _ _ _ _ c => (a _ _ _ _ c).trans (b _ _ _ _ c)

theorem together_rows {w : Y} (yq : y ∈ Q) (wq : w ∈ Q)
    (meet : ∀ x : X, ∃ v ∈ U, v ≠ x ∧ v ∈ N y ∧ v ∈ N w) :
    Together N U Q y w := by
  intro a x L R c
  obtain ⟨v,vu,ne,vy,vw⟩ := meet x
  exact (c.agree v vu y yq vy (.inl ne)).symm.trans (c.agree v vu w wq vw (.inl ne))

noncomputable def cutClass (N : Y → Finset X) (U : Finset X) (Q : Finset Y) (y : Y) :=
  Q.filter (Together N U Q y)

theorem Together.class_eq {w : Y} (a : Together N U Q y w) :
    cutClass N U Q y = cutClass N U Q w := by
  ext z
  simp only [cutClass,mem_filter]
  exact and_congr_right fun _ => ⟨a.symm.trans,a.trans⟩

theorem cutClass_self (N : Y → Finset X) (U : Finset X) (yq : y ∈ Q) :
    y ∈ cutClass N U Q y := mem_filter.mpr ⟨yq,together_self N U Q y⟩

theorem Cut.class_constant (c : Cut N U Q y x L R) (A : Y → Finset X) :
    ConstantOnColors A U Q (cutClass N U Q) R := by
  intro w _ _ v hv _ eq
  have mem : v ∈ cutClass N U Q w := eq.symm ▸ cutClass_self N U hv
  exact (mem_filter.mp mem).2 y x L R c

theorem Cut.shrink (c : Cut N U Q y x L R)
    (sub : ∀ w, A w ⊆ N w) (pos : x ∈ A y) :
    Cut A U Q y x L R :=
  ⟨c.left,c.right,pos,c.yes,c.no,fun v hv w hw vw => c.agree v hv w hw (sub w vw)⟩

end Erdos917.ColumnElim
