import Erdos917.BudgetCover

/-!
# A complete crossing of two internal edges is impossible
-/

namespace Erdos917.Budget
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} {G F : SimpleGraph V} {a b c x y p q : V}
    {A B U W S T P Q : Finset V} {d r i j : ℕ} {f g : V → V}

/-- The common center has another retained spoke to the first anchor.
Deleting that spoke leaves at most three colors on the four endpoints. -/
theorem no_cross (an : Anchors F a b c A B)
    (crit : EdgeCritical G 5) (le : F ≤ G) (nar : Narrow G F)
    (hx : x ∈ B) (hy : y ∈ B) (xy : G.Adj x y)
    (hp : p ∈ A) (hq : q ∈ A)
    (px : G.Adj p x) (py : G.Adj p y) (qx : G.Adj q x) (qy : G.Adj q y) :
    ¬ G.Adj p q := by
  have cx := (an.cols x hx).2
  have cy := (an.cols y hy).2
  have cp := (an.rows p hp).2
  have cq := (an.rows q hq).2
  rcases nar c with low|high
  · exact (low.link_independent cx _ cy xy _ cp px.symm py.symm).elim
  obtain ⟨w,hw⟩ := colorable_delete_iff.mp (crit.erase (le an.ac.symm))
  have miss := high a an.ac.symm w hw
  unfold Full at miss
  push Not at miss
  obtain ⟨z,zc,avoid⟩ := miss
  have ia (u) (h : u ∈ A) : u ≠ c ∧ u ≠ a :=
    ⟨(an.rows u h).2.ne.symm,fun e => (an.outside u (.inl e)).1 h⟩
  have ib (u) (h : u ∈ B) : u ≠ c ∧ u ≠ a :=
    ⟨(an.cols u h).2.ne.symm,fun e => (an.outside u (.inl e)).2 h⟩
  have xc := hw.validAt (ib x hx) (le cx.symm)
  have xz := avoid x cx (ib x hx).2
  let K : Finset (Fin 5) := {z,w c,w x}
  let L := univ \ K
  have size : L.card ≤ 2 := by
    have eq : K.card = 3 := card_triple_eq_three_iff.mpr ⟨zc,xz.symm,xc.symm⟩
    unfold L
    rw [card_sdiff_of_subset (subset_univ _),eq,card_univ,Fintype.card_fin]
  have mem (u) (ok : u ≠ c ∧ u ≠ a) (cu : F.Adj c u) (ux : G.Adj u x) : w u ∈ L := by
    simp [L,K,hw.validAt ok ux,hw.validAt ok (le cu.symm),avoid u cu ok.2]
  intro pq
  exact hw.validAt (ia p hp) pq (same_alternative size
    (mem y (ib y hy) cy xy.symm) (mem p (ia p hp) cp px) (mem q (ia q hq) cq qx)
    (hw.validAt (ib y hy) py.symm) (hw.validAt (ib y hy) qy.symm))

end Erdos917.Budget
