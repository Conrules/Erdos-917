import Erdos917.Critical

/-!
# Exact forcing for the intersections of two binary color lists
-/

namespace Erdos917.Overlay
open SimpleGraph Finset
open scoped Classical

variable {V C : Type*} {G : SimpleGraph V} {f r c g : V → C} {x y z : V}

/-- Use the first map except for possible changes to a common value of the other two. -/
def Compatible (f r c g : V → C) : Prop :=
  ∀ x, g x = f x ∨ g x = r x ∧ g x = c x

def Separates (G : SimpleGraph V) (g : V → C) : Prop :=
  ∀ ⦃x y⦄, G.Adj x y → g x ≠ g y

def Shared (G : SimpleGraph V) (r c : V → C) : Prop :=
  ∀ ⦃x y⦄, G.Adj x y → r x = c x → r y = c y → r x ≠ r y

/-- The least set of vertices fixed by the singleton lists and propagation. -/
inductive Fixed (G : SimpleGraph V) (f r c : V → C) : V → Prop where
  | disagree (x : V) (diff : r x ≠ c x) : Fixed G f r c x
  | unchanged (x : V) (eq : f x = r x) : Fixed G f r c x
  | step {x y : V} (adj : G.Adj x y) (eq : f y = r x) (done : Fixed G f r c y) :
      Fixed G f r c x

theorem Fixed.force (h : Fixed G f r c x) (prop : Separates G g)
    (allow : Compatible f r c g) : g x = f x := by
  induction h with
  | disagree x diff =>
    rcases allow x with e|⟨er,ec⟩
    · exact e
    exact (diff (er.symm.trans ec)).elim
  | unchanged x eq =>
    rcases allow x with e|⟨er,_⟩
    · exact e
    exact er.trans eq.symm
  | @step x y adj eq _ ih =>
    rcases allow x with e|⟨er,_⟩
    · exact e
    exact (prop adj (er.trans (ih.trans eq).symm)).elim

noncomputable def blend (G : SimpleGraph V) (f r c : V → C) (x : V) : C :=
  if Fixed G f r c x then f x else r x

theorem agree_of_free (h : ¬Fixed G f r c x) : r x = c x :=
  by_contra fun ne => h (.disagree x ne)

theorem blend_compatible (G : SimpleGraph V) (f r c : V → C) :
    Compatible f r c (blend G f r c) := by
  intro x
  unfold blend
  split
  · exact Or.inl rfl
  next h => exact Or.inr ⟨rfl,agree_of_free h⟩

theorem blend_eq (x : V) : blend G f r c x = f x ↔ Fixed G f r c x := by
  unfold blend
  split
  next h => exact iff_of_true rfl h
  next h => exact iff_of_false (fun e => h (.unchanged x e.symm)) h

theorem separates_blend (hf : Separates G f) (hc : Shared G r c) :
    Separates G (blend G f r c) := by
  intro x y adj eq
  unfold blend at eq
  split_ifs at eq with hx hy hy'
  · exact hf adj eq
  · exact hy (.step adj.symm eq hx)
  · exact hx (.step adj eq.symm hy')
  exact hc adj (agree_of_free hx) (agree_of_free hy') eq

theorem fixed_iff (hf : Separates G f) (hc : Shared G r c) :
    Fixed G f r c x ↔ ∀ g, Separates G g → Compatible f r c g → g x = f x := by
  refine ⟨fun h _ hg ha => h.force hg ha,fun h => (blend_eq x).mp ?_⟩
  exact h _ (separates_blend hf hc) (blend_compatible _ _ _ _)


end Erdos917.Overlay
