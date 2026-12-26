import Erdos917.FrameCapacity
import Erdos917.Shore

/-!
# Pointwise charges for a four-clique

Only vertices missing exactly two anchors and every center incur
a separate overlap correction.
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {v : Fin 4 → V} {p : V}

noncomputable def cellLabels (F : SimpleGraph V) (v : Fin 4 → V) (p : V) :=
  univ.filter fun i => p ∈ cell F v i

def Escapes (F : SimpleGraph V) (v : Fin 4 → V) (p : V) : Prop :=
  (labels F v p).card = 2 ∧ ∀ k, Center F v k → ¬F.Adj (v k) p

theorem FourFrame.single_label (r : FourFrame G F v) (crit : EdgeCritical G 5)
    (nar : Narrow G F) (le : F ≤ G) (one : (labels F v p).card = 1) :
    (serves G F v p).card = 0 ∧
    1 ≤ (cellLabels F v p).card + (if p ∈ Set.range v then 1 else 0) := by
  obtain ⟨i,eq⟩ := card_eq_one.mp one
  obtain ⟨k,ki,hk⟩ := r.choose i
  have hit : F.Adj (v k) p := by
    by_contra miss
    have h : k ∈ labels F v p := mem_labels.mpr miss
    rw [eq] at h
    exact ki (mem_singleton.mp h)
  have pay := r.capacity crit nar le hk hit (card_pos.mp (by omega))
  refine ⟨by omega,?_⟩
  split
  · omega
  · rename_i out
    have h : i ∈ cellLabels F v p := mem_filter.mpr ⟨mem_univ _,mem_cell.mpr ⟨out,eq⟩⟩
    have := card_pos.mpr ⟨i,h⟩
    omega

theorem FourFrame.point_cost (r : FourFrame G F v) (crit : EdgeCritical G 5)
    (nar : Narrow G F) (le : F ≤ G) (p : V) :
    3 + (serves G F v p).card ≤
      2 * (labels F v p).card + (cellLabels F v p).card +
      (if p ∈ Set.range v then 1 else 0) + (if labels F v p = ∅ then 3 else 0) +
      (if Escapes F v p then 1 else 0) := by
  have bound := card_le_card (serves_subset G F v p)
  by_cases empty : labels F v p = ∅
  · rw [if_pos empty]
    rw [empty,card_empty] at bound
    omega
  have non := Finset.nonempty_iff_ne_empty.mpr empty
  have pos := card_pos.mpr non
  by_cases one : (labels F v p).card = 1
  · obtain ⟨zero,unit⟩ := r.single_label crit nar le one
    omega
  by_cases two : (labels F v p).card = 2
  · by_cases seen : ∃ k, Center F v k ∧ F.Adj (v k) p
    · obtain ⟨k,hk,ep⟩ := seen
      have pay := r.capacity crit nar le hk ep non
      omega
    have ee : Escapes F v p := ⟨two,fun k hk e => seen ⟨k,hk,e⟩⟩
    rw [if_pos ee]
    omega
  omega

theorem label_total (F : SimpleGraph V) (v : Fin 4 → V) :
    (∑ p, (labels F v p).card) = ∑ i, lack F (v i) := by
  simp only [labels,lack,card_filter]
  rw [sum_comm]

theorem cell_total (F : SimpleGraph V) (v : Fin 4 → V) :
    (∑ p, (cellLabels F v p).card) = ∑ i, (cell F v i).card := by
  simp only [cellLabels,card_filter]
  rw [sum_comm]
  simp [cell]

theorem FourFrame.serves_total (r : FourFrame G F v) (crit : EdgeCritical G 5)
    (nar : Narrow G F) (le : F ≤ G) :
    (∑ p, (cellLabels F v p).card) ≤ (∑ p, (serves G F v p).card) + 8 := by
  have pay := sum_le_sum (s := univ) fun i _ => r.cell_count crit nar le i
  have eq : (∑ i, (univ.filter fun p => i ∈ serves G F v p).card) =
      ∑ p, (serves G F v p).card := by
    simp only [card_filter]
    rw [sum_comm]
    simp
  rw [sum_add_distrib,eq,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at pay
  rw [cell_total]
  exact pay

end Erdos917
