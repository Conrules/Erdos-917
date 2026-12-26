import Erdos917.PathTest
import Erdos917.Scheme
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Ring

/-!
# Adding path tests to a deletion scheme

Attach a palette and one path for each of a finite collection of tests.
The extension preserves the designated edges. Any proper five-coloring
would give a coloring of the original sites satisfying all tests.
-/

namespace Erdos917

structure Tests (S C : Type*) (n : ℕ) where
  probe : C → Fin n → S
  off : S → Fin 5
  allowed : ∀ x, off x ≠ 0 ∧ off x ≠ 3

namespace Tests

variable {S C D : Type*} {n : ℕ}

abbrev Space (S C : Type*) (n : ℕ) :=
  Fin 5 ⊕ S ⊕ (C × Fin (n+1)) ⊕ (C × Fin n)

def site (x : S) : Space S C n := .inr (.inl x)
def state (j : C) (i : Fin (n+1)) : Space S C n := .inr (.inr (.inl (j,i)))
def link (j : C) (i : Fin n) : Space S C n := .inr (.inr (.inr (j,i)))

theorem site_injective : Function.Injective (site (S := S) (C := C) (n := n)) :=
  fun _ _ h => Sum.inl.inj (Sum.inr.inj h)

theorem card_space [Fintype S] [Fintype C] :
    Fintype.card (Space S C n) = 5 + Fintype.card S + Fintype.card C * (2*n+1) := by
  simp only [Space, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  ring

variable (t : Tests S C n) (s : Scheme S D 5)

/-- Every path has at least one probe not using its false color. -/
def Pass (f : S → Fin 5) : Prop := ∀ j, ∃ i, f (t.probe j i) ≠ t.off (t.probe j i)

noncomputable def extend (f : S → Fin 5) : Space S C n → Fin 5
  | .inl z => z
  | .inr (.inl x) => f x
  | .inr (.inr (.inl (j,i))) => PathTest.state (t.off ∘ t.probe j) (f ∘ t.probe j) i
  | .inr (.inr (.inr (j,i))) => PathTest.link (t.off ∘ t.probe j) (f ∘ t.probe j) i

noncomputable def attach : Scheme (Space S C n) D 5 where
  target d := (site (s.target d).1,site (s.target d).2)
  paint d := t.extend (s.paint d)

theorem extended {f : S → Fin 5} (h : t.Pass f) (j : C) :
    PathTest.Valid (t.off ∘ t.probe j) (f ∘ t.probe j)
      (t.extend f ∘ state j) (t.extend f ∘ link j) :=
  PathTest.extend (fun i => t.allowed (t.probe j i)) (h j)

theorem site_adj {x y : S} (h : s.graph.Adj x y) :
    (t.attach s).graph.Adj (site x) (site y) := by
  refine ⟨fun he => h.1 (site_injective he), ?_⟩
  intro d hd
  exact congrArg (Sym2.map (site (S := S) (C := C) (n := n))) (h.2 d hd)

theorem retains (h : s.Retains) : (t.attach s).Retains :=
  fun d => t.site_adj s (h d)

/-- Pull a proper coloring back to the original sites, retaining both
the pointwise lists and all disjunctions. -/
theorem recover [Nonempty D] (h : ∀ d, t.Pass (s.paint d))
    (hc : (t.attach s).graph.Colorable 5) :
    ∃ f : S → Fin 5, (∀ ⦃x y⦄, s.graph.Adj x y → f x ≠ f y) ∧
      (∀ x, ∃ d, f x = s.paint d x) ∧ t.Pass f := by
  obtain ⟨g,hg,lists⟩ := (t.attach s).normalize Sum.inl (fun _ _ => rfl) hc
  let f (x : S) := g (site x)
  have sep (x y : Space S C n) (ne : ∀ d, t.extend (s.paint d) x ≠ t.extend (s.paint d) y) :
      g x ≠ g y := hg ((t.attach s).separated ne)
  refine ⟨f,fun _ _ e => hg (t.site_adj s e),fun x => lists (site x),?_⟩
  intro j
  have val : PathTest.Valid (t.off ∘ t.probe j) (f ∘ t.probe j)
      (g ∘ state j) (g ∘ link j) := by
    have ext (d : D) := t.extended (h d) j
    refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
    · obtain ⟨d,hd⟩ := lists (state j 0)
      exact hd.trans (ext d).start
    · obtain ⟨d,hd⟩ := lists (state j (Fin.last n))
      exact hd.trans (ext d).finish
    · intro i
      obtain ⟨d,hd⟩ := lists (state j i)
      exact ((ext d).states i).imp (hd.trans ·) (hd.trans ·)
    · intro i
      obtain ⟨d,hd⟩ := lists (link j i)
      exact ((ext d).links i).imp (hd.trans ·) (fun e => e.imp (hd.trans ·) (hd.trans ·))
    · exact fun i => sep _ _ fun d => (ext d).left i
    · exact fun i => sep _ _ fun d => (ext d).right i
    · exact fun i => sep _ _ fun d => (ext d).probe i
  exact val.someTrue

end Tests
end Erdos917
