import Erdos917.RootedCut
import Erdos917.OutsideMoment

/-!
# Extracting a cut using a proper coloring of the neighborhood
-/

namespace Erdos917.Avoiding
open Finset SimpleGraph EdgeRows Rooted
open scoped Classical

variable {V : Type*} {G : SimpleGraph V} {H : Finset V} {u : ℝ}

theorem color_sum {k : ℕ} (G : SimpleGraph V) (H : Finset V) (c : V → Fin k) :
    (∑ i, count (H.filter fun x => c x = i) H G.Adj) = internalArcs G H := by
  simp_rw [count_degree]
  simp only [sum_filter]
  rw [sum_comm]
  simp only [Finset.sum_ite_eq,mem_univ,if_true]
  exact internal_degree_sum G H

theorem color_cut {k : ℕ} (col : G.Coloring (Fin k)) (H : Finset V) (i : Fin k) :
    let X := H.filter fun x => col x = i
    count X H G.Adj = count X (H \ X) G.Adj := by
  intro X
  rw [count_degree,count_degree]
  refine sum_congr rfl fun x hx => ?_
  have eq : within G H x = within G (H \ X) x := by
    ext y
    rw [mem_within,mem_within,mem_sdiff]
    constructor
    · rintro ⟨hy,e⟩
      refine ⟨⟨hy,fun h => col.valid e ?_⟩,e⟩
      exact (mem_filter.mp hx).2.trans (mem_filter.mp h).2.symm
    exact fun h => ⟨h.1.1,h.2⟩
  rw [deg,deg,eq]

theorem internal_bound (crit : EdgeCritical G 5)
    (bound : ∀ X ⊆ H, ∀ Y ⊆ H, Disjoint X Y → count X Y G.Adj ≤ u) :
    internalArcs G H ≤ 6*u := by
  obtain ⟨c⟩ := crit.colorable
  have one (i : Fin 6) (_ : i ∈ univ) :
      count (H.filter fun x => c x = i) H G.Adj ≤ u := by
    rw [color_cut c H i]
    exact bound _ (filter_subset _ _) _ sdiff_subset
      (disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp hy).2 hx)
  have all := sum_le_sum one
  rw [color_sum,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin] at all
  norm_num at all
  exact all

end Erdos917.Avoiding
