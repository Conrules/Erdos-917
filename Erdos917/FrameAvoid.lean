import Erdos917.FrameAnchor
import Erdos917.MissSeven

/-!
# A terminal conflict can never use a compatible frame label
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {v : Fin 4 → V}
    {x y z p q : V} {i j k l : Fin 4} {f : V → Fin 5} {g : Fin 4 → Fin 5}

theorem Framed.excludes (hx : Framed G F v x i) (r : FourFrame G F v)
    (crit : EdgeCritical G 5) (pair : Coupled G F) (le : F ≤ G) (all : ∀ a, Center F v a)
    (k : Fin 4) : i ∉ stopLabels G F v x k := by
  intro entry
  obtain ⟨p,t,h⟩ := mem_stopLabels.mp entry
  have s := h.source t r crit pair all le
  rcases hx with rfl|w
  · obtain ⟨l,lk,li,_⟩ := other_center k i i
    obtain ⟨f,g,m,rep⟩ := r.full_map crit pair le (all k) (all l) lk.symm
    exact s.avoid l lk.symm f g m (rep.other i s.diff.symm li.symm).symm
  obtain ⟨l,kl,fixed⟩ := w.at_center k
  obtain ⟨f,g,m⟩ := r.list_map crit pair le (all k) (all l) kl
  exact s.avoid l kl f g m (fixed f g m)

theorem FourFrame.no_anchor_stop (r : FourFrame G F v) (crit : EdgeCritical G 5)
    (pair : Coupled G F) (le : F ≤ G) (all : ∀ a, Center F v a) (i : Fin 4) :
    stopCount G F v (v i) = 0 := by
  unfold stopCount
  apply sum_eq_zero
  intro k _
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro j m
  by_cases ji : j = i
  · subst j
    exact Framed.excludes (x:=v i) (.inl rfl) r crit pair le all k m
  obtain ⟨p,t,h⟩ := mem_stopLabels.mp m
  exact mem_labels.mp (h.source t r crit pair all le).miss (all j i ji)

theorem FourFrame.frame_disjoint (r : FourFrame G F v) (crit : EdgeCritical G 5)
    (pair : Coupled G F) (le : F ≤ G) (all : ∀ a, Center F v a) :
    Disjoint (framePart G F v) (terminals G F v) := by
  apply Finset.disjoint_left.mpr
  intro z hz high
  obtain ⟨i,hi⟩ := (mem_filter.mp hz).2
  obtain ⟨k,x,t,h⟩ := r.hit_each crit pair le all (mem_terminals.mp high) i
  exact hi.excludes r crit pair le all k (mem_stopLabels.mpr ⟨x,t,h⟩)


end Erdos917
