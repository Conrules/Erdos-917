import Erdos917.ColumnActive

/-!
# Saving one coordinate in every nonempty family of column labels
-/

namespace Erdos917.ColumnElim
open Finset Module Submodule
open scoped Classical

variable {X Y I J : Type*} {N A M W : Y → Finset X} {U : Finset X}
  {P : I → Finset X} {Q : Finset Y} {D : J → Finset Y}
  {i : I} {j : J} {y : Y} {x : X} {L : X → Prop} {R : Y → Prop}
  {h k m n : ℕ}
  {C : Type*} {g : Y → C} {F : I → Y → C} {S : Finset C}

noncomputable def billed (S : Finset C) : Finset C :=
  if h : S.Nonempty then S.erase (Classical.choose h) else ∅

theorem billed_size (S : Finset C) : (billed S).card = S.card-1 := by
  unfold billed
  split
  · next yes => exact card_erase_of_mem (Classical.choose_spec yes)
  · next no => simp [not_nonempty_iff_eq_empty.mp no]

theorem billed_values (S : Finset C) (v : C → ℚ) :
    ∃ (a : ℚ) (z : C → ℚ), (∀ c ∉ billed S, z c = 0) ∧
      ∀ c ∈ S, v c = a+z c := by
  by_cases yes : S.Nonempty
  · let p := Classical.choose yes
    refine ⟨v p,fun c => if c ∈ S then v c - v p else 0,?_,?_⟩
    · intro c hc
      by_cases h : c ∈ S
      · have eq : c = p := by
          by_contra ne
          apply hc
          rw [billed,dif_pos yes]
          exact mem_erase.mpr ⟨ne,h⟩
        simp only [if_pos h]
        rw [eq,sub_self]
      exact if_neg h
    intro c hc
    simp only [if_pos hc]
    ring
  exact ⟨0,fun _ => 0,fun _ _ => rfl,fun c h => (yes ⟨c,h⟩).elim⟩

noncomputable def activeColors (N : Y → Finset X) (U : Finset X) (Q : Finset Y)
    (g : Y → C) : Finset C :=
  (Q.filter (fun w => (N w ∩ U).Nonempty)).image g

def ConstantOnColors (N : Y → Finset X) (U : Finset X) (Q : Finset Y)
    (g : Y → C) (R : Y → Prop) : Prop :=
  ∀ w ∈ Q, (N w ∩ U).Nonempty → ∀ v ∈ Q, (N v ∩ U).Nonempty →
    g w = g v → (R w ↔ R v)

theorem ConstantOnColors.values (ok : ConstantOnColors N U Q g R) :
    ∃ (a : ℚ) (z : C → ℚ),
      (∀ c ∉ billed (activeColors N U Q g), z c = 0) ∧
      ∀ w ∈ Q, (N w ∩ U).Nonempty → bit (R w) = a+z (g w) := by
  let v (c : C) := bit (∃ w ∈ Q, (N w ∩ U).Nonempty ∧ g w = c ∧ R w)
  obtain ⟨a,z,zero,values⟩ := billed_values (activeColors N U Q g) v
  refine ⟨a,z,zero,?_⟩
  intro w hw hit
  have inS : g w ∈ activeColors N U Q g := mem_image.mpr ⟨w,mem_filter.mpr ⟨hw,hit⟩,rfl⟩
  rw [← values _ inS]
  apply congrArg bit
  apply propext
  exact ⟨fun r => ⟨w,hw,hit,rfl,r⟩,fun ⟨u,hu,vh,e,t⟩ => (ok u hu vh w hw hit e).mp t⟩

end Erdos917.ColumnElim
