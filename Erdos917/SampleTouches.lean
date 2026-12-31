import Erdos917.RepeatRows

/-!
# Testing a repeated label using two random vertices
-/

namespace Erdos917.Sample
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {v : Fin 4 → V}
    {x y z p q u t : V} {i j k : Fin 4} {H : ℕ} {w : V → V → ℕ}

/-- A test using just the edges of F and the four anchor labels.
The sampled vertex is allowed to coincide with an anchor. -/
def Touch (F : SimpleGraph V) (v : Fin 4 → V) (z : V) (i : Fin 4) (t : V) : Prop :=
  i ∈ labels F v z ∧ labels F v t = {i} ∧ F.Adj z t

/-- The two tests count distinct labels. -/
noncomputable def observed (F : SimpleGraph V) (v : Fin 4 → V) (z t u : V) :=
  univ.filter fun i => Touch F v z i t ∨ Touch F v z i u

/-- An edge to a singleton list missing the same label as z cannot
come from that anchor itself. -/
theorem Touch.in_cell (h : Touch F v z i t) : t ∈ cell F v i := by
  refine mem_cell.mpr ⟨?_,h.2.1⟩
  rintro ⟨j,e⟩
  have m : j ∈ labels F v t := mem_labels.mpr (fun a => a.ne e)
  rw [h.2.1,mem_singleton] at m
  apply mem_labels.mp h.1
  rw [← m,e]
  exact h.2.2.symm

theorem Touch.contact (h : Touch F v z i t) (le : F ≤ G) :
    t ∈ cellContacts G F v z i := mem_filter.mpr ⟨h.in_cell,le h.2.2⟩

noncomputable def rare (G F : SimpleGraph V) (v : Fin 4 → V) (z : V) (i : Fin 4) :=
  univ.filter fun t => Touch F v z i t ∧ i ∉ repeats G F v z

theorem rare_size (le : F ≤ G) (v : Fin 4 → V) (z : V) (i : Fin 4) :
    (rare G F v z i).card ≤ 1 := by
  by_cases h : (rare G F v z i).Nonempty
  · obtain ⟨x,m⟩ := h
    obtain ⟨_,t,n⟩ := mem_filter.mp m
    have a : rare G F v z i ⊆ cellContacts G F v z i :=
      fun _ j => (mem_filter.mp j).2.1.contact le
    have k : ¬ 2 ≤ (cellContacts G F v z i).card :=
      fun k => n (mem_filter.mpr ⟨t.1,k⟩)
    exact (card_le_card a).trans (by omega)
  · rw [not_nonempty_iff_eq_empty.mp h,card_empty]
    decide

noncomputable def noise (G F : SimpleGraph V) (v : Fin 4 → V) (z t : V) :=
  univ.filter fun i => t ∈ rare G F v z i

theorem noise_total (le : F ≤ G) (v : Fin 4 → V) (z : V) :
    (∑ t, (noise G F v z t).card) ≤ 4 := by
  unfold noise
  simp only [card_filter]
  rw [sum_comm]
  have m (i : Fin 4) : (∑ t, if t ∈ rare G F v z i then 1 else 0) ≤ (1:ℕ) := by
    rw [← card_filter,filter_mem_eq_inter,univ_inter]
    exact rare_size le _ _ _
  exact (sum_le_sum (fun i _ => m i)).trans (by simp)

theorem observed_subset (G F : SimpleGraph V) (v : Fin 4 → V) (z t u : V) :
    observed F v z t u ⊆ repeats G F v z ∪ (noise G F v z t ∪ noise G F v z u) := by
  intro i m
  by_cases h : i ∈ repeats G F v z
  · exact mem_union_left _ h
  apply mem_union_right
  rcases (mem_filter.mp m).2 with a|b
  · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,a,h⟩⟩)
  · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,b,h⟩⟩)

end Erdos917.Sample
