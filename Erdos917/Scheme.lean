import Erdos917.Critical

/-!
# Graphs specified by deletion colorings

An indexed family of color maps comes with one exceptional pair per
map. Keep every pair which all maps separate except when that pair is
the designated exception. A common palette normalizes any hypothetical
proper coloring and recovers the implied vertex lists.
-/

namespace Erdos917
open SimpleGraph

variable {V D : Type*} {k : ℕ}

/-- The two entries of `target d` are the allowed conflict for `paint d`. -/
structure Scheme (V D : Type*) (k : ℕ) where
  target : D → V × V
  paint : D → V → Fin k

namespace Scheme

variable (s : Scheme V D k)

/-- All edges compatible with the designated deletion maps. -/
def graph : SimpleGraph V where
  Adj x y := x ≠ y ∧ ∀ d, s.paint d x = s.paint d y →
    s(x,y) = s((s.target d).1,(s.target d).2)
  symm := by
    constructor
    intro x y h
    exact ⟨h.1.symm,fun d eq => (Sym2.eq_swap).trans (h.2 d eq.symm)⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem properOff (d : D) :
    ProperOff s.graph (s.target d).1 (s.target d).2 (s.paint d) :=
  fun _ _ adj => adj.2 d

/-- Every designated pair is retained. This condition is checked
separately from the obstruction to a proper coloring. -/
def Retains : Prop := ∀ d, s.graph.Adj (s.target d).1 (s.target d).2

variable [Nonempty D]

theorem separated {x y : V} (h : ∀ d, s.paint d x ≠ s.paint d y) : s.graph.Adj x y := by
  obtain ⟨d⟩ := ‹Nonempty D›
  exact ⟨fun he => h d (congrArg _ he),fun e he => (h e he).elim⟩

/-- A palette fixes the color names. Every vertex then uses one of
the colors occurring there in the prescribed maps. -/
theorem normalize (pal : Fin k → V) (hp : ∀ d i, s.paint d (pal i) = i)
    (hc : s.graph.Colorable k) :
    ∃ c : V → Fin k, (∀ ⦃x y⦄, s.graph.Adj x y → c x ≠ c y) ∧
      ∀ x, ∃ d, c x = s.paint d x := by
  obtain ⟨g⟩ := hc
  let f (i : Fin k) := g (pal i)
  have inj : Function.Injective f := by
    intro i j eq
    by_contra ne
    exact g.valid (s.separated (x := pal i) (y := pal j) fun d => by rwa [hp, hp]) eq
  let e := Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj)
  let c (x : V) := e.symm (g x)
  have proper : ∀ ⦃x y⦄, s.graph.Adj x y → c x ≠ c y :=
    fun _ _ h eq => g.valid h (e.symm.injective eq)
  have fixed (i : Fin k) : c (pal i) = i := e.symm_apply_apply i
  refine ⟨c,proper,?_⟩
  intro x
  by_contra! h
  have adj : s.graph.Adj (pal (c x)) x :=
    s.separated fun d => by rw [hp]; exact h d
  exact proper adj (fixed _)

end Scheme
end Erdos917
