import Erdos917.ColumnAligned

/-!
# Restricting a cut to a prescribed row set
-/

namespace Erdos917.ColumnElim
open Finset Module Submodule
open scoped Classical

variable {X Y I J : Type*} {P : I → Finset X} {Q : J → Finset Y}
  {N M : Y → Finset X} {k H t m n l h v : ℕ} {r : X → ℕ} {u w : Y → ℕ}

noncomputable def sliceRows (S T : Finset X) : Finset S :=
  T.subtype (· ∈ S)

theorem slice_mem {S T : Finset X} {x : S} :
    x ∈ sliceRows S T ↔ x.val ∈ T := by simp [sliceRows]

theorem slice_card (S T : Finset X) :
    (sliceRows S T).card = (T ∩ S).card := by
  rw [sliceRows, card_subtype, filter_mem_eq_inter]

theorem Cut.slice {S U : Finset X} {V : Finset Y} {y : Y} {x : S}
    {L : X → Prop} {R : Y → Prop}
    (cut : Cut N U V y x.val L R) :
    Cut (fun z => sliceRows S (N z)) (sliceRows S U) V y x (fun v => L v.val) R := by
  refine ⟨slice_mem.mpr cut.left, cut.right, slice_mem.mpr cut.edge, cut.yes, cut.no, ?_⟩
  intro z hz w hw zw off
  exact cut.agree _ (slice_mem.mp hz) _ hw (slice_mem.mp zw)
    (off.imp (fun ne eq => ne (Subtype.ext eq)) id)


end Erdos917.ColumnElim
