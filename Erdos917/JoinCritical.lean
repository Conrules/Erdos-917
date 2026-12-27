import Erdos917.JoinColors
import Erdos917.OddCycle

/-!
# Criticality and edge counts for joins of odd cycles
-/

namespace Erdos917.Construction
open SimpleGraph Finset
open scoped Classical

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

def combine {a b : ℕ} (f : V → Fin a) (g : W → Fin b) : V ⊕ W → Fin (a+b) :=
  finSumFinEquiv ∘ Sum.map f g

theorem join_critical [Fintype V] [Fintype W]
    (g : EdgeCritical G 2) (h : EdgeCritical H 2)
    (lg : ∀ v, ∃ w, G.Adj v w) (lh : ∀ v, ∃ w, H.Adj v w) :
    EdgeCritical (acrossJoin G H) 5 := by
  obtain ⟨c⟩ := g.colorable
  obtain ⟨d⟩ := h.colorable
  refine ⟨⟨Coloring.mk (combine (a:=3) (b:=3) c d) ?_⟩,join_obstruction g.obstructed h.obstructed,?_⟩
  · rintro (u|u) (v|v) e eq
    all_goals have t := finSumFinEquiv.injective eq
    · exact c.valid e (Sum.inl.inj t)
    · cases t
    · cases t
    exact d.valid e (Sum.inr.inj t)
  rintro (x|x) (y|y) adj
  all_goals apply colorable_delete_iff.mpr
  · obtain ⟨f,hf⟩ := colorable_delete_iff.mp (g.erase adj)
    refine ⟨combine (a:=2) (b:=3) f d,?_⟩
    rintro (u|u) (v|v) e eq
    all_goals have t := finSumFinEquiv.injective eq
    · rcases Sym2.eq_iff.mp (hf e (Sum.inl.inj t)) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · rfl
      exact Sym2.eq_swap
    · cases t
    · cases t
    exact (d.valid e (Sum.inr.inj t)).elim
  · exact cross_erase g h lg lh x y
  · obtain ⟨f,hf⟩ := cross_erase g h lg lh y x
    exact ⟨f,hf.flip⟩
  obtain ⟨f,hf⟩ := colorable_delete_iff.mp (h.erase adj)
  refine ⟨combine (a:=3) (b:=2) c f,?_⟩
  rintro (u|u) (v|v) e eq
  all_goals have t := finSumFinEquiv.injective eq
  · exact (c.valid e (Sum.inl.inj t)).elim
  · cases t
  · cases t
  rcases Sym2.eq_iff.mp (hf e (Sum.inr.inj t)) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rfl
  exact Sym2.eq_swap

theorem join_live [Nonempty V] [Nonempty W] (z : V ⊕ W) :
    ∃ w, (acrossJoin G H).Adj z w := by
  rcases z with x|y
  · exact ⟨.inr (Classical.arbitrary W),trivial⟩
  exact ⟨.inl (Classical.arbitrary V),trivial⟩

theorem join_arcs [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W) :
    (arcs (acrossJoin G H)).card =
      (arcs G).card + (arcs H).card + 2 * Fintype.card V * Fintype.card W := by
  simp only [arcs_count,outNbr,card_filter,Fintype.sum_sum_type]
  simp [acrossJoin,sum_add_distrib]
  simp only [card_filter]
  ring!

theorem cycle_arcs (n : ℕ) : (arcs (cycleGraph (n+3))).card = 2*(n+3) := by
  rw [arcs_edges,← sum_degrees_eq_twice_card_edges]
  simp [cycleGraph_degree_three_le, mul_comm]

end Erdos917.Construction