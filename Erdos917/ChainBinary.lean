import Erdos917.ChainTally

/-!
# Capacity at a binary list

An exterior source at k with a binary list has k as its other
missing label. In every anchor deletion involving k and a visible
anchor the vertex must use k. This prevents k from being charged
in either of the two private-neighbor counts.
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {v : Fin 4 → V}
    {p z : V} {i j k : Fin 4}

theorem ChainSource.binary (h : ChainSource G F v k z j)
    (r : FourFrame G F v) (crit : EdgeCritical G 5) (pair : Coupled G F)
    (le : F ≤ G) (all : ∀ a, Center F v a) (two : (labels F v z).card = 2) :
    k ∈ (labels F v z \ serves G F v z) \ usedSpare G F v z := by
  have mk : k ∈ labels F v z := mem_labels.mpr (h.hidden two)
  have lab := other_label mk h.miss h.diff two
  have forced (l : Fin 4) (lk : l ≠ k) (lj : l ≠ j) :
      ∃ f g, ListMap G F v k l f g ∧ f z = g k := by
    obtain ⟨f,g,M⟩ := r.list_map crit pair le (all k) (all l) lk.symm
    have ez := label_hit lab lk lj
    obtain ⟨a,mem,col⟩ := M.list z (nonanchor_of_two all two.ge) (Or.inr ez)
    rw [lab,mem_insert,mem_singleton] at mem
    rcases mem with rfl|rfl
    · exact ⟨f,g,M,col⟩
    exact (h.avoid _ lk.symm f g M col).elim
  refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mk,?_⟩,?_⟩
  · obtain ⟨l,lk,lj,_⟩ := other_center k j j
    obtain ⟨f,g,M,col⟩ := forced l lk lj
    exact M.free_color lk.symm col
  intro used
  obtain ⟨p,hp,pz⟩ := usedSpare_adj used
  have cp := hp
  obtain ⟨i,_,eq,_⟩ := cp
  obtain ⟨l,lk,lj,li⟩ := other_center k j i
  obtain ⟨f,g,M,col⟩ := forced l lk lj
  have same := M.lock_fixed lk.symm all hp (Or.inr (label_hit eq li lk))
  exact M.proper _ (hp.out all) _ pz (same.trans col.symm)

theorem FourFrame.binary_capacity (r : FourFrame G F v) (crit : EdgeCritical G 5)
    (pair : Coupled G F) (le : F ≤ G) (all : ∀ a, Center F v a)
    (two : (labels F v z).card = 2) :
    sourceCount G F v z + (usedSpare G F v z).card + (serves G F v z).card ≤ 2 := by
  let S := (labels F v z \ serves G F v z) \ usedSpare G F v z
  have unit (k : Fin 4) : (sourceLabels G F v z k).card ≤ if k ∈ S then 1 else 0 := by
    split
    · apply card_le_one.mpr
      intro i hi j hj
      have u := mem_sourceLabels.mp hi
      have w := mem_sourceLabels.mp hj
      have mem := w.miss
      rw [other_label (mem_labels.mpr (u.hidden two)) u.miss u.diff two,mem_insert,
        mem_singleton] at mem
      exact (mem.resolve_left w.diff.symm).symm
    next nk =>
      apply le_of_eq
      apply card_eq_zero.mpr
      exact eq_empty_iff_forall_notMem.mpr fun j hj =>
        nk ((mem_sourceLabels.mp hj).binary r crit pair le all two)
  have count := sum_le_sum (s := univ) fun k _ => unit k
  rw [← card_filter,filter_mem_eq_inter,univ_inter] at count
  have sub : usedSpare G F v z ⊆ labels F v z \ serves G F v z :=
    fun _ hj => (mem_filter.mp (mem_filter.mp hj).1).1
  have first := card_sdiff_add_card_eq_card sub
  have second := card_sdiff_add_card_eq_card (serves_subset G F v z)
  unfold S at count
  unfold sourceCount
  omega

end Erdos917