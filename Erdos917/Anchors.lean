import Erdos917.Matching
import Erdos917.Rectangle

/-!
# From a triangle in a six-critical graph to a rectangle bound

Only potential blockers are used as witness rows. In particular, a
blocker for one shore has a neighbor on that shore and misses the
opposite anchor. All adjacencies in the proof are in the original graph.
-/

namespace Erdos917
open SimpleGraph
open scoped Classical

variable {V : Type*} {G : SimpleGraph V} {U W : Set V} {a b c : V}

/-- A pair of disjoint shores attached to two sides of an anchor triangle.
No independence or matching assumption occurs in the definition. -/
structure Anchors (G : SimpleGraph V) (a b c : V) (U W : Set V) : Prop where
  ab : G.Adj a b
  ac : G.Adj a c
  bc : G.Adj b c
  disjoint : Disjoint U W
  outside : ∀ t, t = a ∨ t = b ∨ t = c → t ∉ U ∧ t ∉ W
  rows : ∀ u ∈ U, G.Adj b u ∧ G.Adj c u
  cols : ∀ v ∈ W, G.Adj a v ∧ G.Adj c v

/-- Potential blockers for the shore attached to the side opposite `a`. -/
def blockers (G : SimpleGraph V) (a : V) (U : Set V) : Set V :=
  {p | ¬G.Adj a p ∧ ∃ x ∈ U, G.Adj x p}

/-- Cross adjacency on the two subtypes. -/
def across (G : SimpleGraph V) (U W : Set V) (x : U) (y : W) : Prop :=
  G.Adj x.val y.val

/-- Neighborhoods of the potential blockers on a shore. -/
def blockerRows (G : SimpleGraph V) (a : V) (U : Set V) :=
  traces G (fun x : U => x.val) (fun p : blockers G a U => p.val)

/-- Every cross edge is certified using only the potential blockers. -/
theorem Anchors.certified (h : Anchors G a b c U W) (crit : EdgeCritical G 5)
    (x : U) (y : W) (hxy : across G U W x y) :
    Certified (across G U W) (blockerRows G a U) (blockerRows G b W) x y := by
  have edge : G.Adj x.val y.val := hxy
  obtain ⟨g,hg⟩ := colorable_delete_iff.mp (crit.erase edge)
  have ok (t : V) (ht : t = a ∨ t = b ∨ t = c) : t ≠ x.val ∧ t ≠ y.val :=
    ⟨fun e => (h.outside t ht).1 (e.symm ▸ x.property),
     fun e => (h.outside t ht).2 (e.symm ▸ y.property)⟩
  have ha := ok a (.inl rfl)
  have hb := ok b (.inr (.inl rfl))
  have hc := ok c (.inr (.inr rfl))
  have hyU : y.val ∉ U := fun h' => Set.disjoint_left.mp h.disjoint h' y.property
  obtain ⟨p,q,hp,hq,br⟩ := hg.bridge crit.obstructed edge x.property y.property hyU
    (hg.validAt ha h.ab) (hg.validAt ha h.ac) (hg.validAt hb h.bc)
    (fun u hu => ⟨(hg.validAt hb (h.rows u hu).1).symm,
      (hg.validAt hc (h.rows u hu).2).symm⟩)
    (fun v hv => ⟨(hg.validAt ha (h.cols v hv).1).symm,
      (hg.validAt hc (h.cols v hv).2).symm⟩)
  obtain ⟨⟨_,hpx,_,hqy,_⟩,L,R,hl,hr,cut⟩ := br
  have pp : p ∈ blockers G a U :=
    ⟨fun e => hg.validAt ha e hp.symm,x.val,x.property,hpx.symm⟩
  have qq : q ∈ blockers G b W :=
    ⟨fun e => hg.validAt hb e hq.symm,y.val,y.property,hqy.symm⟩
  refine ⟨⟨p,pp⟩,⟨q,qq⟩,⟨hpx.symm,hqy.symm,edge⟩,fun u => L u.val,
    fun v => R v.val,hl,hr,?_⟩
  intro u v huv hne
  have pu : G.Adj u.val p := huv.1
  have qv : G.Adj v.val q := huv.2.1
  apply cut ⟨u.property,pu.symm,v.property,qv.symm,huv.2.2⟩
  exact hne.imp (fun ne he => ne (Subtype.ext he)) (fun ne he => ne (Subtype.ext he))

variable [Fintype V]

/-- The local product estimate in a six-critical graph. Here `m` bounds
the size of an induced matching in the whole graph, and `k` is any
positive integer. -/
theorem Anchors.rectangle (h : Anchors G a b c U W) (crit : EdgeCritical G 5)
    {m k : ℕ} (hm : MatchingBound G m) (hk : 0 < k) :
    capacity (Fintype.card U) (Fintype.card (blockers G a U)) *
      capacity (Fintype.card W) (Fintype.card (blockers G b W)) ≤
    missing (across G U W) +
      allowance (Fintype.card U) (Fintype.card W) 0 (30*m) (30*m) k := by
  have hu : PrivateBound (blockerRows G a U) (30*m) :=
    hm.privateBound crit.colorable _ _
  have hw : PrivateBound (blockerRows G b W) (30*m) :=
    hm.privateBound crit.colorable _ _
  have main := rectangleBound (across G U W) hu hw hk
  rw [uncovered_eq_zero (h.certified crit)] at main
  exact main

end Erdos917
