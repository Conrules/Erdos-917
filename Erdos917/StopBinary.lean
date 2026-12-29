import Erdos917.StopTally

/-!
# Joint capacity of ordinary and shortened obstructions at binary lists
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {v : Fin 4 → V}
    {x y z p q : V} {i j k l a b : Fin 4} {f : V → Fin 5} {g : Fin 4 → Fin 5}


theorem quick_le_old (act : (labels F v z).card = 2 →
    0 < (serves G F v z).card + (usedSpare G F v z).card) :
    quickCount G F v z ≤ sourceCount G F v z :=
  sum_le_sum fun _ _ => card_le_card fun _ h =>
    mem_sourceLabels.mpr ((mem_quickLabels.mp h).old act)

omit [Fintype V] in
theorem Barred.drops_center (u : Barred G F v z j) (r : FourFrame G F v)
    (crit : EdgeCritical G 5) (pair : Coupled G F) (le : F ≤ G)
    (all : ∀ a, Center F v a) (two : (labels F v z).card = 2)
    (hj : j ∈ labels F v z) (h : ChainSource G F v k z i) : k ≠ j := by
  intro e
  subst j
  obtain ⟨a,b,ka,_,ban⟩ := u
  have lab := other_label hj h.miss h.diff two
  obtain ⟨l,lk,li,la⟩ := other_center k i a
  obtain ⟨f,g,M⟩ := r.list_map crit pair le (all k) (all l) lk.symm
  obtain ⟨t,mem,col⟩ := M.list z (nonanchor_of_two all two.ge) (Or.inr (label_hit lab lk li))
  rw [lab,mem_insert,mem_singleton] at mem
  rcases mem with rfl|rfl
  · exact ban _ _ lk.symm (Or.inl ⟨ka,la⟩) _ _ M col
  exact h.avoid _ lk.symm _ _ M col

omit [Fintype V] in
theorem Barred.pays_one (u : Barred G F v z j) (r : FourFrame G F v)
    (crit : EdgeCritical G 5) (pair : Coupled G F) (le : F ≤ G)
    (all : ∀ a, Center F v a) (two : (labels F v z).card = 2)
    (hj : j ∈ labels F v z) : sourceCount G F v z ≤ 1 := by
  let S := (labels F v z).erase j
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
      apply eq_empty_iff_forall_notMem.mpr
      intro i hi
      have h := mem_sourceLabels.mp hi
      exact nk (mem_erase.mpr ⟨u.drops_center r crit pair le all two hj h,
        mem_labels.mpr (h.hidden two)⟩)
  have count := sum_le_sum (s := univ) fun k _ => unit k
  rw [← card_filter,filter_mem_eq_inter,univ_inter] at count
  unfold S at count
  rw [card_erase_of_mem hj,two] at count
  exact count

theorem FourFrame.stop_binary (r : FourFrame G F v) (crit : EdgeCritical G 5)
    (pair : Coupled G F) (le : F ≤ G) (all : ∀ a, Center F v a)
    (two : (labels F v z).card = 2) (pos : 0 < quickCount G F v z) :
    sourceCount G F v z ≤ 1 ∧ quickCount G F v z ≤ 3 := by
  have ex : ∃ k j, j ∈ quickLabels G F v z k := by
    by_contra! none
    have zero : quickCount G F v z = 0 :=
      sum_eq_zero fun k _ => card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr (none k))
    omega
  obtain ⟨k,i,hi⟩ := ex
  have first := mem_quickLabels.mp hi
  refine ⟨first.bar.pays_one r crit pair le all two first.miss,?_⟩
  have bound (l) : (quickLabels G F v z l).card ≤ if l = i then 0 else 1 := by
    have unique (j) (m : j ∈ quickLabels G F v z l) : j = i :=
      r.barred_unique crit pair le all two (mem_quickLabels.mp m).miss first.miss
        (mem_quickLabels.mp m).bar first.bar
    split
    · next e =>
      apply le_of_eq
      exact card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun j m =>
        (mem_quickLabels.mp m).diff (e.trans (unique _ m).symm))
    exact card_le_one.mpr fun j m p q => (unique j m).trans (unique p q).symm
  have h := sum_le_sum (s := univ) fun k _ => bound k
  apply h.trans
  rw [← sum_erase_add _ _ (mem_univ i)]
  have eq : (∑ k ∈ univ.erase i, if k = i then 0 else 1 : ℕ) = ∑ _k ∈ univ.erase i, 1 :=
    sum_congr rfl fun k m => if_neg (mem_erase.mp m).1
  rw [eq]
  simp

end Erdos917
