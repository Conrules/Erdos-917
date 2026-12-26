import Erdos917.Scheme
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum

/-!
# A grid of essential edges

The three parts are a square grid and two sets indexed by `I`.
The row and column switches are auxiliary sites. An outcome selects
one edge between two different parts. The selected endpoints have color
4, and no other cross edge is monochromatic in that outcome.
-/

namespace Erdos917.Grid

inductive Site (R I : Type) where
  | cell (r s : R)
  | left (i : I)
  | right (j : I)
  | row (r : R)
  | col (s : R)

inductive Outcome (R I : Type) where
  | al (r s : R) (i : I)
  | ar (r s : R) (j : I)
  | lr (i j : I)

variable {R I : Type}
open Site Outcome
open scoped Classical

instance [Nonempty I] : Nonempty (Outcome R I) := by
  obtain ⟨i⟩ := ‹Nonempty I›
  exact ⟨lr i i⟩

/-- Enumerate sites without knowing the actual grid dimensions. -/
def siteEquiv : Site R I ≃ (R × R) ⊕ I ⊕ I ⊕ R ⊕ R where
  toFun
    | cell r s => .inl (r,s)
    | left i => .inr (.inl i)
    | right j => .inr (.inr (.inl j))
    | row r => .inr (.inr (.inr (.inl r)))
    | col s => .inr (.inr (.inr (.inr s)))
  invFun
    | .inl (r,s) => cell r s
    | .inr (.inl i) => left i
    | .inr (.inr (.inl j)) => right j
    | .inr (.inr (.inr (.inl r))) => row r
    | .inr (.inr (.inr (.inr s))) => col s
  left_inv := by intro x; cases x <;> rfl
  right_inv := by rintro (⟨r,s⟩ | i | j | r | s) <;> rfl

noncomputable instance [Fintype R] [Fintype I] : Fintype (Site R I) :=
  Fintype.ofEquiv _ siteEquiv.symm

theorem card_site [Fintype R] [Fintype I] : Fintype.card (Site R I) =
    Fintype.card R * Fintype.card R + 2 * Fintype.card I + 2 * Fintype.card R := by
  rw [Fintype.card_congr siteEquiv]
  simp only [Fintype.card_sum, Fintype.card_prod]
  omega

def target : Outcome R I → Site R I × Site R I
  | al r s i => (cell r s, left i)
  | ar r s j => (cell r s, right j)
  | lr i j => (left i, right j)

/-- Activate a row and column exactly when the exceptional pair meets
the grid. The remaining grid sites use colors 0 and 3. -/
noncomputable def paint : Outcome R I → Site R I → Fin 5
  | al r s _, cell x y | ar r s _, cell x y =>
      if y = s then (if x = r then 4 else 3) else 0
  | lr _ _, cell _ _ => 0
  | al _ _ i, left x | lr i _, left x => if x = i then 4 else 1
  | ar _ _ _, left _ => 1
  | ar _ _ j, right y | lr _ j, right y => if y = j then 4 else 2
  | al _ _ _, right _ => 2
  | al r _ _, row x | ar r _ _, row x => if x = r then 3 else 1
  | al _ s _, col y | ar _ s _, col y => if y = s then 0 else 1
  | lr _ _, row _ | lr _ _, col _ => 1

noncomputable def scheme (R I : Type) : Scheme (Site R I) (Outcome R I) 5 :=
  ⟨target, paint⟩

theorem retains : (scheme R I).Retains := by
  intro d
  constructor
  · cases d <;> simp [scheme,target]
  intro e h
  change paint e (target d).1 = paint e (target d).2 at h
  change s((target d).1,(target d).2) = s((target e).1,(target e).2)
  cases d <;> cases e <;> simp only [target,paint] at h ⊢ <;>
    split_ifs at h <;> simp_all

theorem row_adj [Nonempty I] (r s : R) :
    (scheme R I).graph.Adj (cell r s) (row r) := by
  apply Scheme.separated
  intro d
  change paint d _ ≠ paint d _
  cases d <;> simp only [paint] <;> (try split_ifs) <;> simp

theorem col_adj [Nonempty I] (r s : R) :
    (scheme R I).graph.Adj (cell r s) (col s) := by
  apply Scheme.separated
  intro d
  change paint d _ ≠ paint d _
  cases d <;> simp only [paint] <;> (try split_ifs) <;> simp

/-- Individual lists forced by the prescribed maps. -/
def allowed : Site R I → Fin 5 → Prop
  | cell _ _, z => z = 0 ∨ z = 3 ∨ z = 4
  | left _, z => z = 1 ∨ z = 4
  | right _, z => z = 2 ∨ z = 4
  | row _, z => z = 1 ∨ z = 3
  | col _, z => z = 1 ∨ z = 0

theorem paint_allowed (d : Outcome R I) (x : Site R I) : allowed x (paint d x) := by
  cases d <;> cases x <;> simp only [paint,allowed] <;> (try split_ifs) <;> simp

/-- When both grid switches are on, their intersection is forced to 4. -/
theorem forced_cell [Nonempty I] {g : Site R I → Fin 5}
    (proper : ∀ ⦃x y⦄, (scheme R I).graph.Adj x y → g x ≠ g y)
    (lists : ∀ x, allowed x (g x))
    {r s : R} (hr : g (row r) ≠ 1) (hs : g (col s) ≠ 1) :
    g (cell r s) = 4 := by
  have hrow : g (row r) = 3 := (show _ ∨ _ from lists (row r)).resolve_left hr
  have hcol : g (col s) = 0 := (show _ ∨ _ from lists (col s)).resolve_left hs
  have hcell : g (cell r s) = 0 ∨ g (cell r s) = 3 ∨ g (cell r s) = 4 := lists (cell r s)
  exact (hcell.resolve_left fun e => proper (col_adj r s) (e.trans hcol.symm)).resolve_left
    fun e => proper (row_adj r s) (e.trans hrow.symm)

end Erdos917.Grid
