import Erdos917.Lock

/-!
# Independent vertices with a forced color

Two lists of size two containing j have a common center outside
both lists. Use a third deletion at this center to show that their
forced color j is consistent across the two lists.
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {v : Fin 4 → V}
    {i j k : Fin 4} {p q : V}

theorem FourFrame.lock_stable (r : FourFrame G F v)
    (crit : EdgeCritical G 5) (nar : Narrow G F) (le : F ≤ G)
    (all : ∀ k, Center F v k) (hp : Locked G F v j p) (hq : Locked G F v j q) :
    ¬G.Adj p q := by
  intro pq
  obtain ⟨i,ij,lp,sp⟩ := hp
  obtain ⟨a,aj,lq,sq⟩ := hq
  obtain ⟨k,ki,kj,ka⟩ := other_center i j a
  obtain ⟨_,big,y,hy,yp⟩ := mem_filter.mp sp
  obtain ⟨_,_,z,hz,zq⟩ := mem_filter.mp sq
  obtain ⟨x,hx,xy,xz⟩ := leftover big y z
  have out := (mem_cell.mp hx).1
  have e := cell_sees hx ki
  obtain ⟨f,hf⟩ := colorable_delete_iff.mp (crit.erase (le e))
  have ep := label_hit lp ki kj
  have eq := label_hit lq ka kj
  have px := (show Locked G F v j p from ⟨i,ij,lp,sp⟩).apart hx
  have qx := (show Locked G F v j q from ⟨a,aj,lq,sq⟩).apart hx
  have cp := r.lock_color nar le (all k) out e hf ep px lp hy yp xy.symm
  have cq := r.lock_color nar le (all k) out e hf eq qx lq hz zq xz.symm
  exact hf.validAt ⟨ep.ne.symm,px⟩ pq (cp.trans cq.symm)

theorem FourFrame.lock_single (r : FourFrame G F v)
    (crit : EdgeCritical G 5) (nar : Narrow G F) (le : F ≤ G)
    (all : ∀ k, Center F v k) (hp : Locked G F v j p) (hq : labels F v q = {j}) :
    ¬G.Adj p q := by
  intro pq
  obtain ⟨i,ij,lp,sp⟩ := hp
  obtain ⟨k,ki,kj,_⟩ := other_center i j i
  obtain ⟨_,big,y,hy,yp⟩ := mem_filter.mp sp
  obtain ⟨x,hx,xy,xq⟩ := leftover big y q
  have out := (mem_cell.mp hx).1
  have e := cell_sees hx ki
  obtain ⟨f,hf⟩ := colorable_delete_iff.mp (crit.erase (le e))
  have ep := label_hit lp ki kj
  have px := (show Locked G F v j p from ⟨i,ij,lp,sp⟩).apart hx
  have cp := r.lock_color nar le (all k) out e hf ep px lp hy yp xy.symm
  have sees (a) (ne : a ≠ j) : F.Adj (v a) q := by
    by_contra no
    have m : a ∈ labels F v q := mem_labels.mpr no
    rw [hq] at m
    exact ne (mem_singleton.mp m)
  have cq := r.fixed nar le (all k) out e hf kj sees xq.symm
  exact hf.validAt ⟨ep.ne.symm,px⟩ pq (cp.trans cq.symm)

end Erdos917
