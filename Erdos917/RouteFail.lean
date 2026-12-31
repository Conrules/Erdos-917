import Erdos917.RouteStar
import Erdos917.RouteCount

/-!
# Charging only links with no common column in the right witness
-/

namespace Erdos917.ColumnElim
open Finset Module Submodule
open scoped Classical

variable {X Y I J B Z : Type*} {N M : Y → Finset X}
  {P : I → Finset X} {Q : J → Finset Y} {E : Y → Finset I}
  {x : X} {y : Y} {i : I} {j : J} {L : X → Prop} {R : Y → Prop}
  {hub : I → B → X} {leaf : I → B → Z → X} {m : ℕ}
  [Fintype B] [Fintype Z]

variable [Fintype I] [Fintype J]

noncomputable def uncovered (N : Y → Finset X) (leaf : I → B → Z → X) (y : Y) :=
  univ.filter fun i => ∃ b, ∀ z, leaf i b z ∉ N y

noncomputable def failed (N : Y → Finset X) (Q : J → Finset Y)
    (hub : I → B → X) (leaf : I → B → Z → X) (j : J) :=
  univ.filter fun e : I × B × Z =>
    ¬∃ w ∈ Q j, starStart hub e ∈ N w ∧ starEnd leaf e ∈ N w

omit [Fintype J] in
theorem missed_links (N : Y → Finset X) (Q : J → Finset Y)
    (hub : I → B → X) (leaf : I → B → Z → X) :
    Links N Q (starStart hub) (starEnd leaf) (failed N Q hub leaf) := by
  intro j e ok
  by_contra h
  exact ok (mem_filter.mpr ⟨mem_univ _,h⟩)

omit [Fintype J] in
theorem Stars.make [Nonempty Z] (s : Stars P hub leaf) (N : Y → Finset X) :
    ∃ pick, Plan P N (uncovered N leaf) (starStart hub) (starEnd leaf) (pointTo pick) := by
  have use (i : I) (b : B) (w : Y) :
      ∃ z, i ∉ uncovered N leaf w → leaf i b z ∈ N w := by
    by_cases e : i ∈ uncovered N leaf w
    · exact ⟨Classical.arbitrary _,fun ne => (ne e).elim⟩
    by_contra! miss
    exact e (mem_filter.mpr ⟨mem_univ _,b,fun z => (miss z).2⟩)
  choose pick ok using use
  exact ⟨pick,s.plan ok⟩

variable [Fintype X] [Fintype Y] [Nonempty Z]

theorem Stars.count (s : Stars P hub leaf)
    (cert : ∀ y, ∀ x ∈ M y, ∃ i j L R, Cut N (P i) (Q j) y x L R)
    (p : PrivateBound (fun j => (Q j : Set Y)) m) (k : ℕ) :
    k * (∑ y, (M y).card) ≤
      k * ((k+1) * (∑ y, (uncovered N leaf y).card) + Fintype.card X * m) +
      2 * ((k+1) * (∑ j, (failed N Q hub leaf j).card) + Fintype.card J * Fintype.card X) := by
  obtain ⟨pick,plan⟩ := s.make N
  refine route_count (P := P) (N := N) (u := pointTo pick) ?_ p k
  intro y x hx
  obtain ⟨i,j,L,R,c⟩ := cert y x hx
  exact ⟨i,j,L,R,c,c.routes plan (missed_links N Q hub leaf)⟩


end Erdos917.ColumnElim
