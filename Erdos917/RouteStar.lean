import Erdos917.RoutePlan

/-!
# Covering columns with two or more stars of representatives
-/

namespace Erdos917.ColumnElim
open Finset Module Submodule
open scoped Classical

variable {X Y I J B Z : Type*} {N M : Y → Finset X}
  {P : I → Finset X} {Q : J → Finset Y} {E : Y → Finset I}
  {x : X} {y : Y} {i : I} {j : J} {L : X → Prop} {R : Y → Prop}
  {hub : I → B → X} {leaf : I → B → Z → X} {m : ℕ}
  [Fintype B] [Fintype Z]

/-- At least one of the stars avoids any given target row. -/
def Stars (P : I → Finset X) (hub : I → B → X) (leaf : I → B → Z → X) : Prop :=
  ∀ i, ∀ x ∈ P i, ∃ b, hub i b ∈ P i ∧ hub i b ≠ x ∧
     ∀ z, leaf i b z ∈ P i ∧ leaf i b z ≠ x

def starStart (hub : I → B → X) (e : I × B × Z) := hub e.1 e.2.1

def starEnd (leaf : I → B → Z → X) (e : I × B × Z) := leaf e.1 e.2.1 e.2.2

noncomputable def pointTo (pick : I → B → Y → Z) (e : I × B × Z) (w : Y) :=
  bit (e.2.2 = pick e.1 e.2.1 w)

theorem star_sum (hub : I → B → X) (leaf : I → B → Z → X)
    (pick : I → B → Y → Z) (f : X → ℚ) (i : I) (b : B) (w : Y) :
    f (leaf i b (pick i b w)) = f (hub i b) +
      ∑ c : B × Z, (bit (c.1 = b) *
        (f (starEnd leaf (i,c)) - f (starStart hub (i,c)))) * pointTo pick (i,c) w := by
  rw [sum_eq_single (b,pick i b w)]
  · simp only [starEnd,starStart,pointTo,bit_true True.intro]
    ring
  · rintro ⟨d,z⟩ _ ne
    by_cases db : d = b
    · subst d
      have off : z ≠ pick i b w := fun e => ne (by rw [e])
      simp only [pointTo,bit_false off,mul_zero]
    · simp only [bit_false db,zero_mul]
  · exact fun h => (h (mem_univ _)).elim

theorem Stars.plan (s : Stars P hub leaf) {pick : I → B → Y → Z}
    (hit : ∀ i b w, i ∉ E w → leaf i b (pick i b w) ∈ N w) :
    Plan P N E (starStart hub) (starEnd leaf) (pointTo pick) := by
  intro i x hx
  obtain ⟨b,hb,ne,all⟩ := s i x hx
  refine ⟨hub i b,fun c => c.1 = b,fun w => leaf i b (pick i b w),?_,?_,?_⟩
  · rintro ⟨d,z⟩ use
    change d = b at use
    subst d
    exact ⟨hb,ne,all z⟩
  · intro w ew
    exact ⟨(all _).1,(all _).2,hit i b w ew⟩
  · exact fun f w _ => star_sum hub leaf pick f i b w


end Erdos917.ColumnElim
