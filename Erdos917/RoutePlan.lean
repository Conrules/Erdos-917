import Erdos917.RouteSpace

/-!
# Representatives linked by common columns of a witness
-/

namespace Erdos917.ColumnElim
open Finset Module Submodule
open scoped Classical

variable {X Y I J C : Type*} {N M : Y → Finset X}
  {P : I → Finset X} {Q : J → Finset Y} {E : Y → Finset I}
  {x : X} {y : Y} {i : I} {j : J} {L : X → Prop} {R : Y → Prop}
  {D : J → Finset (I × C)} {u : I × C → Y → ℚ} {m : ℕ}
  {lft rgt : I × C → X} [Fintype C]

/-- The formula in the last field is a telescoping identity. In
particular it is valid for the signed edge indicators of paths.
The weights u are independent of the right witness and target. -/
def Plan (P : I → Finset X) (N : Y → Finset X) (E : Y → Finset I)
    (lft rgt : I × C → X) (u : I × C → Y → ℚ) : Prop :=
  ∀ i, ∀ x ∈ P i,
    ∃ (a : X) (sel : C → Prop) (rep : Y → X),
      (∀ c, sel c → lft (i,c) ∈ P i ∧ lft (i,c) ≠ x ∧
        rgt (i,c) ∈ P i ∧ rgt (i,c) ≠ x) ∧
      (∀ w, i ∉ E w → rep w ∈ P i ∧ rep w ≠ x ∧ rep w ∈ N w) ∧
      ∀ f : X → ℚ, ∀ w, i ∉ E w →
        f (rep w) = f a +
          ∑ c, (bit (sel c) * (f (rgt (i,c)) - f (lft (i,c)))) * u (i,c) w

/-- A link succeeds at a witness if the two rows have at least one
common column there. No size or density assumption is made. -/
def Links (N : Y → Finset X) (Q : J → Finset Y)
    (lft rgt : I × C → X) (D : J → Finset (I × C)) : Prop :=
  ∀ j, ∀ t, t ∉ D j → ∃ w ∈ Q j, lft t ∈ N w ∧ rgt t ∈ N w

theorem Cut.routes (c : Cut N (P i) (Q j) y x L R)
    (plan : Plan P N E lft rgt u) (links : Links N Q lft rgt D) :
    Routes E (Q j) (D j) u i R := by
  obtain ⟨a,sel,rep,active,hit,tel⟩ := plan i x c.left
  let f := fun v => bit (L v)
  let cost := fun e => bit (sel e) * (f (rgt (i,e)) - f (lft (i,e)))
  have color (v : X) (hv : v ∈ P i) (ne : v ≠ x) (w : Y) (hw : w ∈ Q j)
      (vw : v ∈ N w) : f v = bit (R w) :=
    congrArg bit (propext (c.agree v hv w hw vw (.inl ne)))
  refine ⟨f a,cost,?_,?_⟩
  · intro e good
    by_cases use : sel e
    · obtain ⟨hl,nl,hr,nr⟩ := active e use
      obtain ⟨w,hw,wl,wr⟩ := links j (i,e) good
      unfold cost
      rw [color _ hr nr w hw wr,color _ hl nl w hw wl,sub_self,mul_zero]
    · exact mul_eq_zero_of_left (bit_false use) _
  · intro w hw ew
    obtain ⟨hr,nr,wr⟩ := hit w ew
    exact (color _ hr nr w hw wr).symm.trans (tel f w ew)


end Erdos917.ColumnElim
