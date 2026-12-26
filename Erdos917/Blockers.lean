import Erdos917.Linked
import Erdos917.Common

/-!
# Distinct nonneighbors from two-color deletion maps

Fix an observer `u`. For every other point `z` on the same side of
its bipartite component, the deletion at `z` gives a neighbor of `z`
of the observer's color. If two such blockers coincided, each point
would separate the other one from the observer. This treats cut
vertices and non-cut vertices in the same proof.
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} {G : SimpleGraph V} {S T : Set V} {a u v w z : V} {f g : V → Fin 5}

/-- A fixed proper assignment with at most two colors on `S`. -/
structure BinaryOn (G : SimpleGraph V) (S : Set V) (f : V → Fin 5) : Prop where
  list : ∃ P : Finset (Fin 5), P.card ≤ 2 ∧ ∀ x ∈ S, f x ∈ P
  proper : ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → f x ≠ f y

theorem TwoOn.binary (h : TwoOn G S) : ∃ f, BinaryOn G S f := by
  obtain ⟨f,P,small,mem,ok⟩ := h
  exact ⟨f,⟨P,small,mem⟩,ok⟩

theorem BinaryOn.mono (h : BinaryOn G S f) (sub : T ⊆ S) : BinaryOn G T f := by
  obtain ⟨P,small,mem⟩ := h.list
  exact ⟨⟨P,small,fun x hx => mem x (sub hx)⟩,
    fun x hx y hy => h.proper x (sub hx) y (sub hy)⟩

theorem BinaryOn.switch (h : BinaryOn G S f) (hu : u ∈ S) (hv : v ∈ S)
    (hw : w ∈ S) (e : G.Adj v w) : f w = f u ↔ f v ≠ f u := by
  obtain ⟨P,small,mem⟩ := h.list
  have ne := h.proper v hv w hw e
  exact ⟨fun eq h' => ne (h'.trans eq.symm),
    fun neq => same_alternative small (mem v hv) (mem w hw) (mem u hu) ne neq⟩

theorem BinaryOn.parity (h : BinaryOn G S f) (h' : BinaryOn G S g)
    (hu : u ∈ S) (p : Linked G S u v) : f v = f u ↔ g v = g u := by
  refine p (fun x => f x = f u ↔ g x = g u) (by simp) ?_
  intro x hx y hy e ih
  exact (h.switch hu hx hy e).trans ((not_congr ih).trans (h'.switch hu hx hy e).symm)

/-- An observer-color blocker for the deletion at `z`. -/
def Blocks (G : SimpleGraph V) (a : V) (S : Set V) (u z w : V) : Prop :=
  G.Adj z w ∧ ∃ g : V → Fin 5, ProperOff G a z g ∧
    BinaryOn G {x | x ∈ S ∧ x ≠ z} g ∧ g w = g u

theorem TwoOff.blocks (h : TwoOff G a S) (crit : EdgeCritical G 5)
    (u : V) (hz : z ∈ S) : ∃ w, Blocks G a S u z w := by
  obtain ⟨g,P,hg,small,mem⟩ := h.deletion z hz
  obtain ⟨w,adj,eq⟩ := hg.flip.blocker crit.obstructed (g u)
  exact ⟨w,adj,g,hg,⟨⟨P,small,fun _ hx => mem _ hx.1 hx.2⟩,
    fun x hx _ _ e => hg.validAt ⟨(h.neighbors x hx.1).ne.symm,hx.2⟩ e⟩,eq⟩

theorem Blocks.misses (h : Blocks G a S u z w) (hu : G.Adj a u) (ne : u ≠ z) :
    ¬ G.Adj u w := by
  obtain ⟨_,g,hg,_,eq⟩ := h
  exact fun e => hg.validAt ⟨hu.ne.symm,ne⟩ e eq.symm

theorem Blocks.separates (h : Blocks G a S u z w) (b : BinaryOn G S f)
    (hu : u ∈ S) (uz : u ≠ z) (va : G.Adj a v) (vz : v ≠ z)
    (vu : f v = f u) (vw : G.Adj v w) :
    ¬ Linked G {x | x ∈ S ∧ x ≠ z} u v := by
  obtain ⟨_,g,hg,pair,eq⟩ := h
  intro path
  have same := ((b.mono (fun _ hx => hx.1)).parity pair ⟨hu,uz⟩ path).mp vu
  exact hg.validAt ⟨va.ne.symm,vz⟩ vw (same.trans eq.symm)

theorem Blocks.unique (h : Blocks G a S u z w) (h' : Blocks G a S u v w)
    (b : BinaryOn G S f) (neigh : ∀ x ∈ S, G.Adj a x)
    (hu : u ∈ S) (hz : z ∈ S) (hv : v ∈ S) (uz : u ≠ z) (uv : u ≠ v)
    (fz : f z = f u) (fv : f v = f u) (p : Linked G S u z) : z = v := by
  by_contra zv
  rcases p.avoid_one zv with path | path
  · exact h'.separates b hu uv (neigh z hz) zv fz h.1 path
  · exact h.separates b hu uz (neigh v hv) (Ne.symm zv) fv h'.1 path

end Erdos917
