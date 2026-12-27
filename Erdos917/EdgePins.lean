import Erdos917.Common
import Erdos917.Trim

/-!
# Private incidences for a family of original edges

Each index x carries an edge from x to p x outside the index set.
The second endpoints may repeat. We work with the original graph.
A deletion coloring that fails a two-color restriction produces
one private incidence for each ordered edge among the remaining
common neighbors.
-/

namespace Erdos917.EdgeRows
open Finset SimpleGraph
open scoped Classical

variable {V : Type*} {G : SimpleGraph V} {I : Finset V} {p : V → V}
    {D : V → V → Prop} {x z : V}

structure Family (G : SimpleGraph V) (I : Finset V) (p : V → V) : Prop where
  edge : ∀ x ∈ I, G.Adj x (p x)
  outside : ∀ x ∈ I, p x ∉ I

def both (G : SimpleGraph V) (p : V → V) (x u : V) : Prop :=
  G.Adj x u ∧ G.Adj (p x) u

def triple (G : SimpleGraph V) (p : V → V) (z : V) (e : V × V) (x : V) : Prop :=
  both G p x z ∧ both G p x e.1 ∧ both G p x e.2

def pinned (G : SimpleGraph V) (I : Finset V) (p : V → V) (D : V → V → Prop)
    (x z : V) (e : V × V) : Prop :=
  triple G p z e x ∧ ∃ w, D x w ∧ ∀ y ∈ I, triple G p z e y → both G p y w → y = x

def fits (G : SimpleGraph V) (D : V → V → Prop) (x z : V) : Prop :=
  ∃ (f : V → Fin 5) (P : Finset (Fin 5)), ProperOff G x z f ∧
    P.card ≤ 2 ∧ ∀ u, D x u → u ≠ z → f u ∈ P

theorem four_colors {a b c d y t : Fin 5} (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d)
    (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d)
    (ya : y ≠ a) (yb : y ≠ b) (yc : y ≠ c) (yd : y ≠ d)
    (ta : t ≠ a) (tb : t ≠ b) (tc : t ≠ c) (td : t ≠ d) : y = t := by
  have hs : ({a,b,c,d} : Finset (Fin 5)).card = 4 := by
    simp [ab,ac,ad,bc,bd,cd]
  have hy : y ∉ ({a,b,c,d} : Finset (Fin 5)) := by simp [ya,yb,yc,yd]
  have top : insert y ({a,b,c,d} : Finset (Fin 5)) = univ :=
    eq_of_subset_of_card_le (subset_univ _) (by rw [card_insert_of_notMem hy,hs,card_univ,
      Fintype.card_fin])
  have mem : t ∈ insert y ({a,b,c,d} : Finset (Fin 5)) := top.symm ▸ mem_univ _
  exact (show t = y from by simpa [ta,tb,tc,td] using mem).symm

theorem Family.pins (h : Family G I p) (crit : EdgeCritical G 5)
    (sub : ∀ i u, D i u → both G p i u) (hx : x ∈ I) (hz : both G p x z)
    (bad : ¬ fits G D x z) {u v : V} (hu : both G p x u) (hv : both G p x v)
    (uz : u ≠ z) (vz : v ≠ z) (uv : G.Adj u v) :
    pinned G I p D x z (u,v) := by
  obtain ⟨f,hf⟩ := colorable_delete_iff.mp (crit.erase hz.1)
  let P := ({f u,f v} : Finset (Fin 5))
  have count : P.card ≤ 2 := by
    unfold P
    exact (card_insert_le _ _).trans (by simp)
  have witness : ∃ w, D x w ∧ w ≠ z ∧ f w ∉ P := by
    by_contra! no
    exact bad ⟨f,P,hf,count,no⟩
  obtain ⟨w,hw,wz,miss⟩ := witness
  have xw := (sub _ _ hw).1
  have off {t} (xt : G.Adj x t) (tz : t ≠ z) : f z ≠ f t := by
    rw [← hf.conflict crit.obstructed]
    exact (hf.validAt ⟨xt.ne.symm,tz⟩ xt.symm).symm
  have wm : f w ≠ f u ∧ f w ≠ f v := by simpa [P] using miss
  refine ⟨⟨hz,hu,hv⟩,w,hw,?_⟩
  intro y hy ha hyw
  by_contra ne
  have py : p y ≠ x := fun eq => h.outside y hy (eq.symm ▸ hx)
  have y0 := fun {t} (e : G.Adj y t) => hf.validAt ⟨ne,ha.1.1.ne⟩ e
  have y1 := fun {t} (e : G.Adj (p y) t) => hf.validAt ⟨py,ha.1.2.ne⟩ e
  exact y0 (h.edge y hy) (four_colors (off hu.1 uz) (off hv.1 vz) (off xw wz)
    (hf.validAt ⟨hu.1.ne.symm,uz⟩ uv) wm.1.symm wm.2.symm
    (y0 ha.1.1) (y0 ha.2.1.1) (y0 ha.2.2.1) (y0 hyw.1)
    (y1 ha.1.2) (y1 ha.2.1.2) (y1 ha.2.2.2) (y1 hyw.2))

end Erdos917.EdgeRows
