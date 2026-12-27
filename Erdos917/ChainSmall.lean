import Erdos917.ChainTally

/-!
# Capacities at lists of sizes one, three and four

For a triple list, compare the sources at the unique visible center
with those at each of the three hidden centers. Each comparison uses
just the deletion of the edge between the two centers.
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {v : Fin 4 → V}
    {z : V} {k l : Fin 4} {f : V → Fin 5} {g : Fin 4 → Fin 5}

omit [Fintype V] in
theorem ListMap.interchange (M : ListMap G F v k l f g) : ListMap G F v l k f g :=
  ⟨M.proper,fun x out view => M.list x out (Or.symm view)⟩

omit [Fintype V] in
theorem source_subset : sourceLabels G F v z k ⊆ labels F v z :=
  fun _ h => (mem_sourceLabels.mp h).miss

omit [Fintype V] in
theorem source_without_center :
    sourceLabels G F v z k ⊆ (labels F v z).erase k :=
  fun _ h => mem_erase.mpr ⟨(mem_sourceLabels.mp h).diff.symm,(mem_sourceLabels.mp h).miss⟩

omit [Fintype V] in
theorem four_capacity (G F : SimpleGraph V) (v : Fin 4 → V) (z : V) :
    sourceCount G F v z ≤ 12 := by
  have bound (k) : (sourceLabels G F v z k).card ≤ 3 := by
    have e : sourceLabels G F v z k ⊆ univ.erase k :=
      fun j h => mem_erase.mpr ⟨(mem_sourceLabels.mp h).diff.symm,mem_univ j⟩
    exact (card_le_card e).trans (by simp)
  exact (sum_le_sum (s := univ) fun k _ => bound k).trans (by simp)

omit [Fintype V] in
theorem one_capacity (G : SimpleGraph V) (one : (labels F v z).card = 1) :
    sourceCount G F v z ≤ 3 := by
  obtain ⟨i,hi⟩ := card_eq_one.mp one
  have bound (k) : (sourceLabels G F v z k).card ≤ if k = i then 0 else 1 := by
    split
    · next e =>
      have h := card_le_card (source_without_center (G:=G) (F:=F) (v:=v) (z:=z) (k:=k))
      simpa [e,hi] using h
    exact (card_le_card source_subset).trans one.le
  have h := sum_le_sum (s := univ) fun k _ => bound k
  apply h.trans
  rw [← sum_erase_add _ _ (mem_univ i)]
  have eq : (∑ k ∈ univ.erase i, if k = i then 0 else 1 : ℕ) = ∑ _k ∈ univ.erase i, 1 :=
    sum_congr rfl fun k m => if_neg (mem_erase.mp m).1
  rw [eq]
  simp

theorem FourFrame.single_capacity (r : FourFrame G F v) (crit : EdgeCritical G 5)
    (pair : Coupled G F) (le : F ≤ G) (all : ∀ a, Center F v a)
    (one : (labels F v z).card = 1) (out : z ∉ Set.range v) :
    sourceCount G F v z = 0 := by
  refine sum_eq_zero fun k _ => card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr ?_)
  intro j mem
  have h := mem_sourceLabels.mp mem
  obtain ⟨i,hi⟩ := card_eq_one.mp one
  have ji := h.miss
  rw [hi,mem_singleton] at ji
  subst i
  obtain ⟨f,g,M⟩ := r.list_map crit pair le (all k) (all j) h.diff
  exact h.avoid _ h.diff f g M (M.cell_fixed h.diff (mem_cell.mpr ⟨out,hi⟩))

omit [Fintype V] in
theorem FourFrame.triple_capacity (r : FourFrame G F v) (crit : EdgeCritical G 5)
    (pair : Coupled G F) (le : F ≤ G) (all : ∀ a, Center F v a)
    (three : (labels F v z).card = 3) : sourceCount G F v z ≤ 6 := by
  have count := visible_sum F v z
  obtain ⟨l,hl⟩ := card_pos.mp (show 0 < (visible F v z).card by omega)
  have hit := mem_visible.mp hl
  have no : l ∉ labels F v z := fun m => mem_labels.mp m hit
  have full : insert l (labels F v z) = univ :=
    eq_univ_of_card _ (by rw [card_insert_of_notMem no,three,Fintype.card_fin])
  let L := sourceLabels G F v z l
  have unit (k) (mem : k ∈ labels F v z) :
      (sourceLabels G F v z k).card + (if k ∈ L then 1 else 0) ≤ 2 := by
    have sub := source_without_center (G:=G) (F:=F) (v:=v) (z:=z) (k:=k)
    have size := card_erase_of_mem mem
    split
    · next yes =>
      have kl : k ≠ l := fun e => no (e ▸ mem)
      obtain ⟨f,g,M⟩ := r.list_map crit pair le (all k) (all l) kl
      obtain ⟨i,mi,eq⟩ := M.list z (nonanchor_of_two all (by omega)) (Or.inr hit)
      have ik : i ≠ k := by
        rintro rfl
        exact (mem_sourceLabels.mp yes).avoid _ kl.symm f g M.interchange eq
      have strict : sourceLabels G F v z k ⊂ (labels F v z).erase k :=
        ⟨sub,fun rev => (mem_sourceLabels.mp (rev (mem_erase.mpr ⟨ik,mi⟩))).avoid _ kl f g M eq⟩
      have lt := card_lt_card strict
      omega
    have := card_le_card sub
    omega
  have h := sum_le_sum unit
  have eq : (labels F v z).filter (· ∈ L) = L := by
    rw [filter_mem_eq_inter,inter_eq_right.mpr (show L ⊆ labels F v z from source_subset)]
  rw [sum_add_distrib,← card_filter,eq,sum_const,three,smul_eq_mul] at h
  unfold sourceCount
  rw [← full,sum_insert no,add_comm]
  exact h

end Erdos917