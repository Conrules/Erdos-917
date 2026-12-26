import Erdos917.Anchors
import Erdos917.Blockers

/-!
# Forced vertices on a shore

Call a vertex active for the opposite shore if its neighbors there
contain an edge. When a different vertex on its own shore is used
for deletion, every active vertex receives the color of the opposite
anchor. This requires only the one-endpoint narrowing property.
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} {F G : SimpleGraph V} {a b c x : V} {A B : Finset V}

/-- The neighbors in the given set contain an edge. -/
def SeesEdge (G : SimpleGraph V) (B : Finset V) (t : V) : Prop :=
  ∃ y ∈ B, ∃ z ∈ B, G.Adj y z ∧ G.Adj t y ∧ G.Adj t z

theorem Anchors.reverse {U W : Set V} (h : Anchors F a b c U W) :
    Anchors F b a c W U := by
  refine ⟨h.ab.symm,h.bc,h.ac,h.disjoint.symm,?_,h.cols,h.rows⟩
  intro t ht
  exact (h.outside t (by tauto)).symm

theorem Anchors.binary (h : Anchors F a b c A B) (crit : EdgeCritical G 5)
    (le : F ≤ G) (nar : Narrow G F) : ∃ g, BinaryOn G A g := by
  rcases nar.common crit le h.bc with ind | off
  · exact ⟨fun _ => 0,⟨{0},by simp,by simp⟩,
      fun u hu v hv e => (ind _ (h.rows u hu) _ (h.rows v hv) e).elim⟩
  obtain ⟨g,pair⟩ := (off.erase (x := a) ⟨h.ab.symm,h.ac.symm⟩).binary
  exact ⟨g,pair.mono (fun t ht =>
    ⟨h.rows t ht,fun eq => (h.outside t (.inl eq)).1 ht⟩)⟩

theorem Anchors.forced (h : Anchors F a b c A B) (crit : EdgeCritical G 5)
    (le : F ≤ G) (nar : Narrow G F) (hx : x ∈ A) :
    ∃ g : V → Fin 5, ProperOff G c x g ∧
      ∀ t ∈ A, SeesEdge G B t → t ≠ x → g t = g a := by
  have cx := (h.rows x hx).2
  obtain ⟨g,hg⟩ := colorable_delete_iff.mp (crit.erase (le cx))
  refine ⟨g,hg,?_⟩
  intro t ht sees ne
  obtain ⟨y,hy,z,hz,yz,ty,tz⟩ := sees
  have cy := (h.cols y hy).2
  have cz := (h.cols z hz).2
  rcases nar c with low | high
  · exact (low.link_independent h.ac.symm y cy (le (h.cols y hy).1)
      z cz (le (h.cols z hz).1) yz).elim
  have miss := high x cx g hg
  unfold Full at miss
  push Not at miss
  obtain ⟨d,dc,avoid⟩ := miss
  have xa : x ≠ a := fun e => (h.outside x (.inl e)).1 hx
  have ca := h.ac.symm
  have ac := hg.validAt ⟨ca.ne.symm,xa.symm⟩ (le h.ac)
  have ad := avoid a ca xa.symm
  let K : Finset (Fin 5) := {d,g c,g a}
  let L := univ \ K
  have size : L.card ≤ 2 := by
    have eq : K.card = 3 := card_triple_eq_three_iff.mpr ⟨dc,ad.symm,ac.symm⟩
    unfold L
    rw [card_sdiff_of_subset (subset_univ _),eq,card_univ,Fintype.card_fin]
  have valid (u : V) (hu : u ∈ B) : u ≠ c ∧ u ≠ x :=
    ⟨(h.cols u hu).2.ne.symm,fun e => Set.disjoint_left.mp h.disjoint (e ▸ hx) hu⟩
  have two (u : V) (cu : F.Adj c u) (ux : u ≠ x) (ua : g u ≠ g a) : g u ∈ L := by
    have uc := hg.validAt ⟨cu.ne.symm,ux⟩ (le cu.symm)
    simp [L,K,ua,uc,avoid u cu ux]
  have side (u : V) (hu : u ∈ B) : g u ∈ L :=
    two u (h.cols u hu).2 (valid u hu).2 (hg.validAt (valid u hu) (le (h.cols u hu).1.symm))
  have ok : t ≠ c ∧ t ≠ x := ⟨(h.rows t ht).2.ne.symm,ne⟩
  by_contra neq
  exact hg.validAt (valid y hy) yz (same_alternative size
    (two t (h.rows t ht).2 ne neq) (side y hy) (side z hz)
    (hg.validAt ok ty) (hg.validAt ok tz))

theorem Anchors.private_active (h : Anchors F a b c A B) (crit : EdgeCritical G 5)
    (le : F ≤ G) (nar : Narrow G F) (hx : x ∈ A) :
    ∃ p, ¬F.Adj a p ∧ G.Adj x p ∧ ∀ y ∈ A, SeesEdge G B y → G.Adj y p → y = x := by
  obtain ⟨g,hg,eq⟩ := h.forced crit le nar hx
  obtain ⟨p,adj,same⟩ := hg.flip.blocker crit.obstructed (g a)
  have xa : x ≠ a := fun e => (h.outside x (.inl e)).1 hx
  refine ⟨p,fun ep => hg.validAt ⟨h.ac.ne,xa.symm⟩ (le ep) same.symm,adj,?_⟩
  intro y hy sees yp
  by_contra ne
  exact hg.validAt ⟨(h.rows y hy).2.ne.symm,ne⟩ yp ((eq y hy sees ne).trans same.symm)

theorem Anchors.active_independent (h : Anchors F a b c A B) (crit : EdgeCritical G 5)
    (le : F ≤ G) (nar : Narrow G F) (large : 3 ≤ A.card)
    {u v : V} (hu : u ∈ A) (hv : v ∈ A) (su : SeesEdge G B u) (sv : SeesEdge G B v) :
    ¬G.Adj u v := by
  have ex : ∃ x ∈ A, x ∉ ({u,v} : Finset V) := by
    by_contra! all
    have cnt := (card_le_card (show A ⊆ {u,v} from fun _ h' => all _ h')).trans
      (card_le_two)
    omega
  obtain ⟨t,ht,ne⟩ := ex
  simp only [mem_insert,mem_singleton,not_or] at ne
  obtain ⟨g,hg,eq⟩ := h.forced crit le nar ht
  exact fun e => hg.validAt ⟨(h.rows u hu).2.ne.symm,(Ne.symm ne.1)⟩ e
    ((eq u hu su (Ne.symm ne.1)).trans (eq v hv sv (Ne.symm ne.2)).symm)

end Erdos917
