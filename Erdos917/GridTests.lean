import Erdos917.Grid
import Erdos917.Tests

/-!
# Five disjunctions for the grid

At least two of the three parts must use color 4. The grid uses it
when a row switch and a column switch are active. The five tests
ensure that if either of the other parts is inactive then both kinds
of switches must be active, and the other two parts cannot both be
inactive. This forces a monochromatic cross pair.
-/

namespace Erdos917.Grid
open Site Outcome

inductive Check where
  | rowLeft | colLeft | rowRight | colRight | sides
  deriving DecidableEq

instance : Fintype Check where
  elems := {.rowLeft,.colLeft,.rowRight,.colRight,.sides}
  complete := by intro c; cases c <;> simp

theorem card_check : Fintype.card Check = 5 := by decide

variable {R I : Type} {n : ℕ}

/-- All inactive probes have color 1 except those on the right. -/
def off : Site R I → Fin 5
  | right _ => 2
  | _ => 1

def first (p : I → R) : Check → I → Site R I
  | .rowLeft, i | .rowRight, i => row (p i)
  | .colLeft, i | .colRight, i => col (p i)
  | .sides, i => left i

def second : Check → I → Site R I
  | .rowLeft, i | .colLeft, i => left i
  | .rowRight, i | .colRight, i | .sides, i => right i

/-- The surjection `p` allows repeated probes, so that all paths
have the same length. -/
def paths (p : I → R) (e : Fin n ≃ I ⊕ I) : Tests (Site R I) Check n where
  probe c i := Sum.elim (first p c) (second c) (e i)
  off := off
  allowed := by intro x; cases x <;> simp [off]

def signal (p : I → R) (g : Site R I → Fin 5) (c : Check) : Prop :=
  (∃ i, g (first p c i) ≠ off (first p c i)) ∨
    ∃ j, g (second c j) ≠ off (second (R := R) c j)

theorem pass_iff (p : I → R) (e : Fin n ≃ I ⊕ I) (g : Site R I → Fin 5) :
    (paths p e).Pass g ↔ ∀ c, signal p g c := by
  constructor
  · intro h c
    obtain ⟨i,hi⟩ := h c
    change g (Sum.elim (first p c) (second c) (e i)) ≠
      off (Sum.elim (first p c) (second c) (e i)) at hi
    cases h' : e i with
    | inl x => exact Or.inl ⟨x,by simpa only [h',Sum.elim_inl] using hi⟩
    | inr y => exact Or.inr ⟨y,by simpa only [h',Sum.elim_inr] using hi⟩
  · intro h c
    rcases h c with ⟨i,hi⟩ | ⟨j,hj⟩
    · exact ⟨e.symm (.inl i),by simpa only [paths,Equiv.apply_symm_apply,Sum.elim_inl] using hi⟩
    · exact ⟨e.symm (.inr j),by simpa only [paths,Equiv.apply_symm_apply,Sum.elim_inr] using hj⟩

/-- Each designated deletion map passes all five tests. -/
theorem pass_paint {p : I → R} (hp : Function.Surjective p) (e : Fin n ≃ I ⊕ I)
    (d : Outcome R I) : (paths p e).Pass (paint d) := by
  rw [pass_iff]
  cases d with
  | al r s i =>
    obtain ⟨x,hx⟩ := hp r
    obtain ⟨y,hy⟩ := hp s
    intro c
    cases c
    · exact Or.inl ⟨x, by simp [first,paint,off,hx]⟩
    · exact Or.inl ⟨y, by simp [first,paint,off,hy]⟩
    · exact Or.inl ⟨x, by simp [first,paint,off,hx]⟩
    · exact Or.inl ⟨y, by simp [first,paint,off,hy]⟩
    · exact Or.inl ⟨i, by simp [first,paint,off]⟩
  | ar r s j =>
    obtain ⟨x,hx⟩ := hp r
    obtain ⟨y,hy⟩ := hp s
    intro c
    cases c
    · exact Or.inl ⟨x, by simp [first,paint,off,hx]⟩
    · exact Or.inl ⟨y, by simp [first,paint,off,hy]⟩
    · exact Or.inl ⟨x, by simp [first,paint,off,hx]⟩
    · exact Or.inl ⟨y, by simp [first,paint,off,hy]⟩
    · exact Or.inr ⟨j, by simp [second,paint,off]⟩
  | lr i j =>
    intro c
    cases c
    · exact Or.inr ⟨i, by simp [second,paint,off]⟩
    · exact Or.inr ⟨i, by simp [second,paint,off]⟩
    · exact Or.inr ⟨j, by simp [second,paint,off]⟩
    · exact Or.inr ⟨j, by simp [second,paint,off]⟩
    · exact Or.inr ⟨j, by simp [second,paint,off]⟩

/-- The five disjunctions are incompatible with a proper coloring
respecting the site lists. -/
theorem impossible [Nonempty I] {g : Site R I → Fin 5}
    (proper : ∀ ⦃x y⦄, (scheme R I).graph.Adj x y → g x ≠ g y)
    (lists : ∀ x, allowed x (g x))
    {p : I → R} (h : ∀ c, signal p g c) : False := by
  have left4 (i : I) (hi : g (left i) ≠ 1) : g (left i) = 4 :=
    (show _ ∨ _ from lists (left i)).resolve_left hi
  have right4 (j : I) (hj : g (right j) ≠ 2) : g (right j) = 4 :=
    (show _ ∨ _ from lists (right j)).resolve_left hj
  have diff (d : Outcome R I) : g (target d).1 ≠ g (target d).2 :=
    proper (retains d)
  rcases h .sides with ⟨i,hi⟩ | ⟨j,hj⟩
  · have li := left4 i hi
    have none : ¬∃ j, g (right j) ≠ 2 := by
      rintro ⟨j,hj⟩
      exact diff (lr i j) (li.trans (right4 j hj).symm)
    obtain ⟨x,hx⟩ := Or.resolve_right (h .rowRight) none
    obtain ⟨y,hy⟩ := Or.resolve_right (h .colRight) none
    have cell4 := forced_cell proper lists (r := p x) (s := p y) hx hy
    exact diff (al (p x) (p y) i) (cell4.trans li.symm)
  · have rj := right4 j hj
    have none : ¬∃ i, g (left i) ≠ 1 := by
      rintro ⟨i,hi⟩
      exact diff (lr i j) ((left4 i hi).trans rj.symm)
    obtain ⟨x,hx⟩ := Or.resolve_right (h .rowLeft) none
    obtain ⟨y,hy⟩ := Or.resolve_right (h .colLeft) none
    have cell4 := forced_cell proper lists (r := p x) (s := p y) hx hy
    exact diff (ar (p x) (p y) j) (cell4.trans rj.symm)

/-- This graph is not five-colorable, but every designated edge
can be deleted to give an explicit five-coloring. -/
theorem obstruction [Nonempty I] {p : I → R} (hp : Function.Surjective p)
    (e : Fin n ≃ I ⊕ I) :
    let s := (paths p e).attach (scheme R I)
    ¬ s.graph.Colorable 5 ∧ s.Retains ∧
      ∀ d, ProperOff s.graph (s.target d).1 (s.target d).2 (s.paint d) := by
  intro s
  refine ⟨?_,(paths p e).retains _ retains,s.properOff⟩
  intro hc
  obtain ⟨g,proper,lists,pass⟩ :=
    (paths p e).recover (scheme R I) (pass_paint hp e) hc
  apply impossible proper _ ((pass_iff p e g).mp pass)
  intro x
  obtain ⟨d,hd⟩ := lists x
  rw [hd]
  exact paint_allowed d x

end Erdos917.Grid
