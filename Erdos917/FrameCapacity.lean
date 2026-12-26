import Erdos917.Cells

/-!
# Capacity of a private neighbor

A vertex adjacent in the retained graph to a center cannot serve
all its missing labels. Choose a deletion that leaves at least one
of its witnesses present for each such label.
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {v : Fin 4 → V}
    {i j k : Fin 4} {x y p : V}

theorem cell_unique (hi : x ∈ cell F v i) (hj : x ∈ cell F v j) : i = j := by
  have eq := (mem_cell.mp hi).2.symm.trans (mem_cell.mp hj).2
  simpa using eq

theorem serves_subset (G F : SimpleGraph V) (v : Fin 4 → V) (p : V) :
    serves G F v p ⊆ labels F v p := filter_subset _ _

theorem FourFrame.capacity (r : FourFrame G F v)
    (crit : EdgeCritical G 5) (nar : Narrow G F) (le : F ≤ G)
    (hk : Center F v k) (ep : F.Adj (v k) p) (non : (labels F v p).Nonempty) :
    (serves G F v p).card < (labels F v p).card := by
  by_contra! enough
  have eq := eq_of_subset_of_card_le (serves_subset G F v p) enough
  obtain ⟨i,hi⟩ := non
  obtain ⟨_,large,y,hy,yp⟩ := mem_filter.mp (show i ∈ serves G F v p from eq.symm ▸ hi)
  obtain ⟨x,hx,away⟩ : ∃ x ∈ cell F v i, x ∉ ({p,y} : Finset V) := by
    by_contra! all
    have count := (card_le_card (show cell F v i ⊆ {p,y} from fun _ hx => all _ hx)).trans
      (card_le_two)
    omega
  simp only [mem_insert,mem_singleton,not_or] at away
  have ki : k ≠ i := fun same => (mem_labels.mp hi) (same ▸ ep)
  have e := cell_sees hx ki
  have out := (mem_cell.mp hx).1
  obtain ⟨f,hf⟩ := colorable_delete_iff.mp (crit.erase (le e))
  obtain ⟨j,kj,color⟩ := r.palette nar le hk out e hf ep (Ne.symm away.1)
  have ok : p ≠ v k ∧ p ≠ x := ⟨ep.ne.symm,(Ne.symm away.1)⟩
  have hj : j ∈ labels F v p := mem_labels.mpr fun adj => hf.validAt ok (le adj.symm) color
  obtain ⟨z,hz,zp,zx⟩ : ∃ z ∈ cell F v j, G.Adj z p ∧ z ≠ x := by
    by_cases same : i = j
    · subst j
      exact ⟨y,hy,yp,(Ne.symm away.2)⟩
    obtain ⟨_,_,z,hz,zp⟩ := mem_filter.mp (show j ∈ serves G F v p from eq.symm ▸ hj)
    exact ⟨z,hz,zp,fun h => same (cell_unique hx (h ▸ hz))⟩
  have fixed := r.fixed nar le hk out e hf kj (fun _ h => cell_sees hz h) zx
  exact hf.validAt ok zp.symm (color.trans fixed.symm)

omit [Fintype V] in
theorem FourFrame.blank_unique (r : FourFrame G F v)
    (crit : EdgeCritical G 5) (nar : Narrow G F) (le : F ≤ G)
    (hx : labels F v x = ∅) (hy : labels F v y = ∅) : x = y := by
  have all {p : V} (h : labels F v p = ∅) (j : Fin 4) : F.Adj (v j) p := by
    by_contra miss
    have m : j ∈ labels F v p := mem_labels.mpr miss
    simp [h] at m
  have out : x ∉ Set.range v := by
    rintro ⟨i,eq⟩
    exact (all hx i).ne eq
  by_contra ne
  obtain ⟨k,_,hk⟩ := r.choose 0
  obtain ⟨f,hf⟩ := colorable_delete_iff.mp (crit.erase (le (all hx k)))
  obtain ⟨j,_,eq⟩ := r.palette nar le hk out (all hx k) hf (all hy k) (Ne.symm ne)
  exact hf.validAt ⟨(all hy k).ne.symm,Ne.symm ne⟩ (le (all hy j).symm) eq

end Erdos917
