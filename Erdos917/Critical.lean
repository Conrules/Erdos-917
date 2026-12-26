import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

/-!
# Deleting one edge of a critical graph

The upper-bound problem allows isolated vertices.  We therefore use edge
criticality throughout this file.  Every result here also applies when
deleting vertices is required to lower the chromatic number.
-/

namespace Erdos917
open SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {k : ℕ} {x y : V}

/-- A graph of chromatic number `k + 1` whose every edge deletion is
`k`-colorable. For the six-color question take `k = 5`. -/
structure EdgeCritical (G : SimpleGraph V) (k : ℕ) : Prop where
  colorable : G.Colorable (k + 1)
  obstructed : ¬ G.Colorable k
  erase : ∀ ⦃x y⦄, G.Adj x y → (G.deleteEdges {s(x,y)}).Colorable k

theorem EdgeCritical.chromaticNumber (h : EdgeCritical G k) :
    G.chromaticNumber = (k : ℕ∞) + 1 :=
  SimpleGraph.chromaticNumber_eq_iff_colorable_not_colorable.mpr
    ⟨h.colorable, h.obstructed⟩

/-- A proper coloring off a single unordered pair, expressed as a condition
on the original adjacency relation. -/
def ProperOff (G : SimpleGraph V) (x y : V) {C : Type*} (f : V → C) : Prop :=
  ∀ ⦃u v⦄, G.Adj u v → f u = f v → s(u,v) = s(x,y)

theorem colorable_delete_iff :
    (G.deleteEdges {s(x,y)}).Colorable k ↔ ∃ f : V → Fin k, ProperOff G x y f := by
  constructor
  · rintro ⟨c⟩
    refine ⟨c, ?_⟩
    intro u v huv he
    by_contra hne
    exact c.valid (deleteEdges_adj.mpr ⟨huv, hne⟩) he
  · rintro ⟨f, hf⟩
    refine ⟨Coloring.mk f ?_⟩
    intro u v huv he
    obtain ⟨h, hne⟩ := deleteEdges_adj.mp huv
    exact hne (hf h he)

variable {f : V → Fin k}

theorem ProperOff.flip (h : ProperOff G x y f) : ProperOff G y x f := by
  intro u v huv hcol
  rw [h huv hcol, Sym2.eq_iff]
  exact Or.inr ⟨rfl, rfl⟩

/-- The ends coincide in every coloring after deletion. -/
theorem ProperOff.conflict (h : ProperOff G x y f) (hn : ¬ G.Colorable k) :
    f x = f y := by
  by_contra hxy
  apply hn
  refine ⟨Coloring.mk f ?_⟩
  intro u v huv he
  rcases Sym2.eq_iff.mp (h huv he) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hxy he
  · exact hxy he.symm

/-- A color missing at one end could be assigned to that end, fixing
the only possible conflict. Thus every color occurs on a neighbor. -/
theorem ProperOff.blocker (h : ProperOff G x y f) (hn : ¬ G.Colorable k) (a : Fin k) :
    ∃ p, G.Adj x p ∧ f p = a := by
  classical
  by_contra hmiss
  apply hn
  refine ⟨Coloring.mk (fun v => if v = x then a else f v) ?_⟩
  intro u v huv he
  by_cases hu : u = x
  · subst u
    rw [if_pos rfl, if_neg huv.ne.symm] at he
    exact hmiss ⟨v, huv, he.symm⟩
  by_cases hv : v = x
  · subst v
    rw [if_neg hu, if_pos rfl] at he
    exact hmiss ⟨u, huv.symm, he⟩
  rw [if_neg hu, if_neg hv] at he
  rcases Sym2.eq_iff.mp (h huv he) with h' | h'
  · exact hu h'.1
  · exact hv h'.2

/-- All deletion witnesses can be chosen in one function. For nonedges
this version uses the constant zero coloring. -/
theorem EdgeCritical.deletionWitnesses (h : EdgeCritical G (k + 1)) :
    ∃ w : V → V → V → Fin (k + 1), ∀ ⦃u v⦄, G.Adj u v →
      ProperOff G u v (w u v) ∧ w u v u = w u v v ∧
      (∀ a, ∃ p, G.Adj u p ∧ w u v p = a) ∧
      (∀ a, ∃ p, G.Adj v p ∧ w u v p = a) := by
  classical
  have hex (u v : V) : ∃ c : V → Fin (k + 1), G.Adj u v → ProperOff G u v c := by
    by_cases huv : G.Adj u v
    · obtain ⟨c,hc⟩ := colorable_delete_iff.mp (h.erase huv)
      exact ⟨c, fun _ => hc⟩
    · exact ⟨fun _ => 0, fun h' => (huv h').elim⟩
  choose w hw using hex
  refine ⟨w, ?_⟩
  intro u v huv
  have hc := hw u v huv
  exact ⟨hc, hc.conflict h.obstructed, hc.blocker h.obstructed,
    hc.flip.blocker h.obstructed⟩

end Erdos917
