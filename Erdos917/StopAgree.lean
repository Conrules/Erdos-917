import Erdos917.StopQuick

/-!
# Forcing the same color in a centered chain and a short implication
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {v : Fin 4 → V}
    {x y z p q : V} {i j k l a b : Fin 4} {f : V → Fin 5} {g : Fin 4 → Fin 5}


theorem FourFrame.binary_quick (r : FourFrame G F v) (crit : EdgeCritical G 5)
    (pair : Coupled G F) (le : F ≤ G) (all : ∀ a, Center F v a)
    (t : ChainTarget G F v k x) (h : ChainColor G F v k x p j)
    (two : (labels F v p).card = 2)
    (pos : 0 < (serves G F v p).card + (usedSpare G F v p).card) :
    QuickColor G F v p j := by
  obtain ⟨i,hi,ban⟩ := ready_color all pos
  have neq : j ≠ i := by
    intro e
    obtain ⟨a,ai,block⟩ := ban
    obtain ⟨l,lk,li,la⟩ := other_center k i a
    obtain ⟨f,g,M⟩ := r.list_map crit pair le (all k) (all l) lk.symm
    have test : k ≠ i ∧ l ≠ i ∨ k ≠ a ∧ l ≠ a := by
      by_cases ki : k = i
      · exact .inr ⟨fun w => ai (w.symm.trans ki),la⟩
      exact .inl ⟨ki,li⟩
    exact block k l lk.symm test _ _ M (e ▸ h.color t all M lk.symm)
  exact ban.force all neq (other_label hi (h.data t).2.1 neq.symm two)

theorem ChainTarget.start_quick (t : ChainTarget G F v k x)
    (one : (labels F v x).card = 1) {j : Fin 4}
    (start : labels F v x \ serves G F v x = {j}) :
    QuickColor G F v x j := by
  have mem : j ∈ labels F v x :=
    sdiff_subset (show j ∈ labels F v x \ serves G F v x by rw [start]; simp)
  have ex : labels F v x = {j} :=
    (eq_of_subset_of_card_le (singleton_subset_iff.mpr mem) (by simp [one])).symm
  obtain ⟨a,aj,_⟩ := other_center j j j
  exact ⟨a,j,aj.symm,aj.symm,fun _ _ kl _ _ _ M => M.cell_fixed kl (mem_cell.mpr ⟨t.out,ex⟩)⟩
end Erdos917
