import Erdos917.OverlayRoute

/-!
# Paths forced by three deletion colorings of an uncolorable graph
-/

namespace Erdos917.Overlay
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} {G : SimpleGraph V} {k : ℕ} {x y u v p q : V}
    {f r c : V → Fin k}

theorem shared_of_distinct (hr : ProperOff G u v r) (hc : ProperOff G p q c)
    (diff : s(u,v) ≠ s(p,q)) : Shared G r c := by
  intro a b adj ea eb eq
  apply diff
  exact (hr adj eq).symm.trans (hc adj (ea.symm.trans (eq.trans eb)))

theorem shared_delete (h : Shared G r c) (x y : V) :
    Shared (G.deleteEdges {s(x,y)}) r c :=
  fun _ _ adj => h (deleteEdges_adj.mp adj).1

theorem proper_delete (h : ProperOff G x y f) :
    Separates (G.deleteEdges {s(x,y)}) f :=
  fun _ _ adj same => (deleteEdges_adj.mp adj).2 (h (deleteEdges_adj.mp adj).1 same)

theorem conflict_fixed (no : ¬G.Colorable k) (adj : G.Adj x y)
    (hf : ProperOff G x y f) (common : Shared G r c) :
    Fixed (G.deleteEdges {s(x,y)}) f r c x := by
  let H := G.deleteEdges {s(x,y)}
  let g := blend H f r c
  have prop : Separates H g :=
    separates_blend (proper_delete hf) (shared_delete common x y)
  have off : ProperOff G x y g := by
    intro a b ab eq
    by_contra notpair
    exact prop (deleteEdges_adj.mpr ⟨ab,notpair⟩) eq
  have hit := off.conflict no
  by_contra free
  have gx : g x = r x := if_neg free
  by_cases fixed : Fixed H f r c y
  · have gy : g y = f y := if_pos fixed
    exact free (.unchanged x ((hf.conflict no).trans (gy.symm.trans (hit.symm.trans gx))))
  have gy : g y = r y := if_neg fixed
  exact common adj (agree_of_free free) (agree_of_free fixed) (gx.symm.trans (hit.trans gy))

theorem three_deletions (no : ¬G.Colorable k) (adj : G.Adj x y)
    (hf : ProperOff G x y f) (hr : ProperOff G u v r) (hc : ProperOff G p q c)
    (diff : s(u,v) ≠ s(p,q)) (change : r x = c x → f x ≠ r x) :
    ∃ P, Route (G.deleteEdges {s(x,y)}) f r c x P ∧ (x :: P).Nodup := by
  have common := shared_of_distinct hr hc diff
  exact (conflict_fixed no adj hf common).simple_route (shared_delete common x y) change


end Erdos917.Overlay
