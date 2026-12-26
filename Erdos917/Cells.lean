import Erdos917.Frame

/-!
# A private neighbor for a single missing label

A vertex need not be a retained neighbor of its private witness.
Counting witnesses in the original graph is essential on both sides.
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} {G F : SimpleGraph V} {v : Fin 4 → V}
    {i j k : Fin 4} {x y p : V}

noncomputable def labels (F : SimpleGraph V) (v : Fin 4 → V) (p : V) :=
  univ.filter fun i => ¬ F.Adj (v i) p

@[simp] theorem mem_labels : i ∈ labels F v p ↔ ¬ F.Adj (v i) p := by simp [labels]

variable [Fintype V]

noncomputable def cell (F : SimpleGraph V) (v : Fin 4 → V) (i : Fin 4) :=
  univ.filter fun x => x ∉ Set.range v ∧ labels F v x = {i}

@[simp] theorem mem_cell : x ∈ cell F v i ↔ x ∉ Set.range v ∧ labels F v x = {i} := by
  simp [cell]

theorem cell_sees (hx : x ∈ cell F v i) (ne : j ≠ i) : F.Adj (v j) x := by
  by_contra e
  have m : j ∈ labels F v x := mem_labels.mpr e
  rw [(mem_cell.mp hx).2] at m
  exact ne (mem_singleton.mp m)

/-- Labels by which a vertex could serve a nontrivial cell. -/
noncomputable def serves (G F : SimpleGraph V) (v : Fin 4 → V) (p : V) :=
  (labels F v p).filter fun i => 3 ≤ (cell F v i).card ∧ ∃ x ∈ cell F v i, G.Adj x p

theorem FourFrame.private_cell (r : FourFrame G F v)
    (crit : EdgeCritical G 5) (nar : Narrow G F) (le : F ≤ G) (hx : x ∈ cell F v i) :
    ∃ p, i ∈ labels F v p ∧ G.Adj x p ∧ ∀ y ∈ cell F v i, G.Adj y p → y = x := by
  obtain ⟨k,ki,hk⟩ := r.choose i
  have edge := cell_sees hx ki
  have out := (mem_cell.mp hx).1
  obtain ⟨f,hf⟩ := colorable_delete_iff.mp (crit.erase (le edge))
  obtain ⟨p,adj,eq⟩ := hf.flip.blocker crit.obstructed (f (v i))
  have ok : v i ≠ v k ∧ v i ≠ x :=
    ⟨fun e => ki (r.inj e.symm),fun e => out ⟨i,e⟩⟩
  refine ⟨p,mem_labels.mpr (fun e => hf.validAt ok (le e) eq.symm),adj,?_⟩
  intro y hy yp
  by_contra ne
  have same := r.fixed nar le hk out edge hf ki (fun _ h => cell_sees hy h) ne
  exact hf.validAt ⟨(cell_sees hy ki).ne.symm,ne⟩ yp (same.trans eq.symm)

theorem FourFrame.cell_count (r : FourFrame G F v)
    (crit : EdgeCritical G 5) (nar : Narrow G F) (le : F ≤ G) (i : Fin 4) :
    (cell F v i).card ≤ (univ.filter fun p => i ∈ serves G F v p).card + 2 := by
  by_cases large : 3 ≤ (cell F v i).card
  · choose p hp using fun x : ↥(cell F v i) => r.private_cell crit nar le x.property
    have inj : Function.Injective p := by
      intro x y e
      exact Subtype.ext ((hp y).2.2 _ x.property (e ▸ (hp x).2.1))
    have sub : univ.image p ⊆ univ.filter (fun q => i ∈ serves G F v q) := by
      intro q h
      obtain ⟨x,_,rfl⟩ := mem_image.mp h
      exact mem_filter.mpr ⟨mem_univ _,mem_filter.mpr
        ⟨(hp x).1,large,x.val,x.property,(hp x).2.1⟩⟩
    have pay := card_le_card sub
    rw [card_image_of_injective _ inj,card_univ,Fintype.card_coe] at pay
    omega
  omega

end Erdos917
