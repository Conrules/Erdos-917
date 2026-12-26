import Erdos917.Critical
import Mathlib.Combinatorics.SimpleGraph.Subgraph
import Mathlib.Order.Minimal

/-!
# Critical subgraphs and essential edges

An edge is essential for a non-five-colorable graph if deleting it
makes the graph five-colorable. Every such edge survives in every
minimal obstruction. We will use the stronger criticality condition in
which deleting a vertex also lowers the chromatic number.
-/

namespace Erdos917
open SimpleGraph

variable {V W : Type*} {F G : SimpleGraph V} {x y : V} {k : ℕ}

/-- The vertex and edge conditions, spelled out using mathlib graphs.
These are the two conditions in the formal-conjectures statement of
Erdős problem 917. -/
def StrictCritical (G : SimpleGraph V) (r : ℕ) : Prop :=
  (G.chromaticNumber = r ∧ ∀ v : V,
    ((⊤ : G.Subgraph).deleteVerts {v}).coe.chromaticNumber <
      (⊤ : G.Subgraph).coe.chromaticNumber) ∧
  ∀ e ∈ G.edgeSet, (G.deleteEdges {e}).chromaticNumber < G.chromaticNumber

/-- Lift a deletion coloring to a proper coloring by using a new
color at the first endpoint. -/
noncomputable def liftColor (x : V) (f : V → Fin k) (u : V) : Fin (k+1) := by
  classical
  exact if u = x then Fin.last k else (f u).castSucc

theorem ProperOff.lift {f : V → Fin k} (h : ProperOff G x y f) :
    ∀ ⦃u v⦄, G.Adj u v → liftColor x f u ≠ liftColor x f v := by
  classical
  intro u v huv he
  by_cases hu : u = x
  · have hv : v ≠ x := hu ▸ huv.ne.symm
    simp [liftColor,hu,hv] at he
    exact Fin.castSucc_ne_last (f v) he.symm
  by_cases hv : v = x
  · simp [liftColor,hu,hv] at he
  have eq : f u = f v := by simpa [liftColor,hu,hv] using he
  rcases Sym2.eq_iff.mp (h huv eq) with e | e
  · exact hu e.1
  · exact hv e.2

theorem ProperOff.mono {f : V → Fin k} (h : ProperOff G x y f) (le : F ≤ G) :
    ProperOff F x y f :=
  fun _ _ e => h (le e)

theorem ProperOff.pull {f : V → Fin k} {K : SimpleGraph W} {u v : W}
    (h : ProperOff G x y f) (i : W ↪ V)
    (le : ∀ ⦃a b⦄, K.Adj a b → G.Adj (i a) (i b))
    (hx : i u = x) (hy : i v = y) : ProperOff K u v (f ∘ i) := by
  intro a b hab he
  have eq := h (le hab) he
  rw [← hx, ← hy] at eq
  exact Sym2.eq_iff.mpr ((Sym2.eq_iff.mp eq).imp
    (fun e => ⟨i.injective e.1,i.injective e.2⟩)
    (fun e => ⟨i.injective e.1,i.injective e.2⟩))

theorem EdgeCritical.strict (h : EdgeCritical G k)
    (live : ∀ v, ∃ u, G.Adj v u) : StrictCritical G (k+1) := by
  have drop {u v : V} (huv : G.Adj u v) :
      (G.deleteEdges {s(u,v)}).chromaticNumber < G.chromaticNumber := by
    rw [h.chromaticNumber]
    exact ENat.lt_natCast_add_one_iff.mpr (chromaticNumber_le_iff_colorable.mpr (h.erase huv))
  refine ⟨⟨by simpa using h.chromaticNumber, ?_⟩, ?_⟩
  · intro v
    obtain ⟨u,hu⟩ := live v
    obtain ⟨f,hf⟩ := colorable_delete_iff.mp (h.erase hu)
    have col : ((⊤ : G.Subgraph).deleteVerts {v}).coe.Colorable k := by
      refine ⟨Coloring.mk (fun a => f a.val) ?_⟩
      intro a b hab eq
      have he := Subgraph.deleteVerts_adj.mp hab
      have adj : G.Adj a.val b.val := he.2.2.2.2
      rcases Sym2.eq_iff.mp (hf adj eq) with e | e
      · exact he.2.1 e.1
      · exact he.2.2.2.1 e.2
    rw [chromaticNumber_congr Subgraph.topIso, h.chromaticNumber]
    exact ENat.lt_natCast_add_one_iff.mpr (chromaticNumber_le_iff_colorable.mpr col)
  · rintro ⟨u,v⟩ he
    exact drop (G.mem_edgeSet.mp he)

/-- Taking a minimal noncolorable spanning subgraph cannot lose any
of the original essential edges. -/
theorem minimalObstruction [Finite V] (h : ¬ F.Colorable 5) :
    ∃ G : SimpleGraph V, G ≤ F ∧ EdgeCritical G 5 ∧
      ∀ ⦃x y⦄, F.Adj x y → (F.deleteEdges {s(x,y)}).Colorable 5 → G.Adj x y := by
  classical
  let S := {G : SimpleGraph V | G ≤ F ∧ ¬ G.Colorable 5}
  obtain ⟨G,⟨le,bad⟩,min⟩ := (Set.toFinite S).exists_minimal ⟨F,le_rfl,h⟩
  have erase : ∀ ⦃u v⦄, G.Adj u v → (G.deleteEdges {s(u,v)}).Colorable 5 := by
    intro u v huv
    by_contra ne
    have rev : G ≤ G.deleteEdges {s(u,v)} := min
      ⟨(deleteEdges_le _).trans le, ne⟩ (deleteEdges_le _)
    exact (deleteEdges_adj.mp (rev huv)).2 rfl
  have edge : ∃ u v, G.Adj u v := by
    by_contra! none
    exact bad ⟨Coloring.mk (fun _ => 0) (fun {u v} e => (none u v e).elim)⟩
  obtain ⟨u,v,huv⟩ := edge
  obtain ⟨f,hf⟩ := colorable_delete_iff.mp (erase huv)
  refine ⟨G,le,⟨⟨Coloring.mk (liftColor u f) (fun {_ _} e => hf.lift e)⟩,bad,erase⟩,?_⟩
  intro x y _ del
  by_contra miss
  apply bad
  apply Colorable.mono_left _ del
  intro a b hab
  refine deleteEdges_adj.mpr ⟨le hab,?_⟩
  intro eq
  apply miss
  exact G.mem_edgeSet.mp (show s(x,y) ∈ G.edgeSet from (show s(a,b) = s(x,y) from eq) ▸
    G.mem_edgeSet.mpr hab)

/-- An embedded strict critical core. The projection is inverse to
the embedding at both endpoints of every essential edge. Its behavior
at isolated vertices of the minimal subgraph is immaterial. -/
structure Core (F : SimpleGraph V) (n : ℕ) where
  graph : SimpleGraph (Fin n)
  into : Fin n ↪ V
  project : V → Fin n
  sub : ∀ ⦃x y⦄, graph.Adj x y → F.Adj (into x) (into y)
  critical : EdgeCritical graph 5
  strict : StrictCritical graph 6
  keep : ∀ ⦃x y⦄, F.Adj x y → (F.deleteEdges {s(x,y)}).Colorable 5 →
    into (project x) = x ∧ into (project y) = y ∧ graph.Adj (project x) (project y)

/-- Remove all isolated vertices and label the remaining vertices by
an initial segment, preserving every essential edge and deletion map. -/
theorem exists_core [Fintype V] (h : ¬ F.Colorable 5) :
    ∃ n ≤ Fintype.card V, Nonempty (Core F n) := by
  classical
  obtain ⟨G,le,crit,keep⟩ := minimalObstruction h
  let S := {v : V // ∃ u, G.Adj v u}
  have live : Nonempty S := by
    by_contra nh
    exact crit.obstructed ⟨Coloring.mk (fun _ => 0)
      (fun {u v} e => (nh ⟨⟨u,v,e⟩⟩).elim)⟩
  let n := Fintype.card S
  let equ : S ≃ Fin n := Fintype.equivFin _
  let i : Fin n ↪ V :=
    ⟨fun a => (equ.symm a).val,fun _ _ he => equ.symm.injective (Subtype.ext he)⟩
  let r (v : V) := if hv : ∃ u, G.Adj v u then equ ⟨v,hv⟩ else equ (Classical.choice live)
  have inv (v : V) (hv : ∃ u, G.Adj v u) : i (r v) = v := by
    change (equ.symm (r v)).val = v
    simp [r,hv]
  let K := SimpleGraph.comap i G
  have obj : ¬ K.Colorable 5 := by
    rintro ⟨c⟩
    apply crit.obstructed
    refine ⟨Coloring.mk (fun v => c (r v)) ?_⟩
    intro u v huv
    apply c.valid
    change G.Adj (i (r u)) (i (r v))
    rwa [inv u ⟨v,huv⟩,inv v ⟨u,huv.symm⟩]
  have sub : ∀ ⦃a b⦄, K.Adj a b → G.Adj (i a) (i b) := fun _ _ e => e
  have erase : ∀ ⦃a b⦄, K.Adj a b → (K.deleteEdges {s(a,b)}).Colorable 5 := by
    intro a b e
    obtain ⟨f,hf⟩ := colorable_delete_iff.mp (crit.erase (sub e))
    exact colorable_delete_iff.mpr ⟨f ∘ i,hf.pull i sub rfl rfl⟩
  have co : K.Colorable 6 := crit.colorable.of_hom ⟨i,fun {_ _} e => sub e⟩
  have ec : EdgeCritical K 5 := ⟨co,obj,erase⟩
  have deg (a : Fin n) : ∃ b, K.Adj a b := by
    have hne : ∃ v, G.Adj (i a) v := (equ.symm a).property
    obtain ⟨v,hv⟩ := hne
    refine ⟨r v,?_⟩
    change G.Adj (i a) (i (r v))
    rwa [inv v ⟨i a,hv.symm⟩]
  refine ⟨n,Fintype.card_le_of_injective Subtype.val Subtype.val_injective,
    ⟨⟨K,i,r,fun _ _ e => le (sub e),ec,ec.strict deg,?_⟩⟩⟩
  intro x y e del
  have ge := keep e del
  have hx := inv x ⟨y,ge⟩
  have hy := inv y ⟨x,ge.symm⟩
  exact ⟨hx,hy,show G.Adj (i (r x)) (i (r y)) by rwa [hx,hy]⟩

end Erdos917
