import Erdos917.Relay
import Erdos917.SecondCost

/-!
# Counting only labels used at some center

In the second private-neighbor estimate it is enough to count
a spare label if at least one center sees a unique locked neighbor
in that label. This gives a way to rule out some of the charges
using the colorings obtained from anchor edges.
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {v : Fin 4 → V}

noncomputable def usedSpare (G F : SimpleGraph V) (v : Fin 4 → V) (q : V) :=
  (spare G F v q).filter fun j => (ports G F v j q).Nonempty

theorem usedSpare_size (G F : SimpleGraph V) (v : Fin 4 → V) (q : V) :
    (usedSpare G F v q).card + (serves G F v q).card ≤ (labels F v q).card :=
  (Nat.add_le_add_right (card_le_card (show usedSpare G F v q ⊆ spare G F v q from
    filter_subset _ _)) _).trans (spare_card G F v q)

theorem usedSpare_adj {j : Fin 4} {q : V} (mem : j ∈ usedSpare G F v q) :
    ∃ p, Locked G F v j p ∧ G.Adj p q := by
  obtain ⟨k,hk⟩ := (mem_filter.mp mem).2
  obtain ⟨p,hp,_,pq,_⟩ := (mem_filter.mp hk).2
  exact ⟨p,hp,pq⟩

theorem FourFrame.used_count (r : FourFrame G F v) (crit : EdgeCritical G 5)
    (nar : Narrow G F) (le : F ≤ G) (all : ∀ k, Center F v k) (j : Fin 4) :
    (univ.filter fun p => j ∈ lockLabels G F v p).card ≤
    (univ.filter fun q => j ∈ usedSpare G F v q).card := by
  let A := univ.filter fun p => j ∈ lockLabels G F v p
  let B := univ.filter fun q => j ∈ usedSpare G F v q
  have part (k : Fin 4) : (A.filter fun p => k ∈ visible F v p).card ≤
      (B.filter fun q => k ∈ ports G F v j q).card := by
    refine (r.ports_injection crit nar le all j k).trans (card_le_card ?_)
    intro q hq
    obtain ⟨mem,port⟩ := mem_filter.mp hq
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,
      mem_filter.mpr ⟨(mem_filter.mp mem).2,k,port⟩⟩,port⟩
  have pay := sum_le_sum (s := univ) fun k _ => part k
  rw [double_incidences _ (visible F v),double_incidences _ (ports G F v j)] at pay
  have two (p : V) (hp : p ∈ A) : (visible F v p).card = 2 :=
    Locked.visible_two (mem_filter.mp (mem_filter.mp hp).2).2
  have bound : (∑ _ ∈ A, 2) ≤ ∑ _ ∈ B, 2 :=
    le_trans (sum_congr rfl two).symm.le
      (pay.trans (sum_le_sum fun q _ => ports_bound G F v j q))
  rw [sum_const,sum_const,smul_eq_mul,smul_eq_mul] at bound
  change A.card ≤ B.card
  omega

theorem FourFrame.used_total (r : FourFrame G F v) (crit : EdgeCritical G 5)
    (nar : Narrow G F) (le : F ≤ G) (all : ∀ k, Center F v k) :
    (∑ p, (lockLabels G F v p).card) ≤ ∑ p, (usedSpare G F v p).card := by
  have total := sum_le_sum (s := univ) fun j _ => r.used_count crit nar le all j
  rw [double_incidences univ (lockLabels G F v),double_incidences univ (usedSpare G F v)] at total
  exact total

end Erdos917
