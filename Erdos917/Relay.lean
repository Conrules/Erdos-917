import Erdos917.Spare
import Erdos917.Ports

/-!
# Double counting the second witnesses

For each fixed label count a locked vertex once from each of its
two visible centers. At any given center the new witnesses must be
distinct. A single spare label is used from at most two centers.
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

theorem double_incidences {X Y : Type*} [Fintype Y] [DecidableEq Y] (S : Finset X) (A : X → Finset Y) :
    (∑ y, (S.filter fun x => y ∈ A x).card) = ∑ x ∈ S, (A x).card := by
  simp only [card_filter]
  rw [sum_comm]
  simp

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {v : Fin 4 → V}

noncomputable def lockLabels (G F : SimpleGraph V) (v : Fin 4 → V) (p : V) :=
  univ.filter fun j => Locked G F v j p

theorem FourFrame.ports_injection (r : FourFrame G F v) (crit : EdgeCritical G 5)
    (nar : Narrow G F) (le : F ≤ G) (all : ∀ k, Center F v k) (j k : Fin 4) :
    ((univ.filter fun p => j ∈ lockLabels G F v p).filter fun p => k ∈ visible F v p).card ≤
    ((univ.filter fun q => j ∈ spare G F v q).filter fun q => k ∈ ports G F v j q).card := by
  let S := (univ.filter fun p => j ∈ lockLabels G F v p).filter fun p => k ∈ visible F v p
  have prop (p : S) : Locked G F v j p.val ∧ F.Adj (v k) p.val :=
    ⟨(mem_filter.mp (mem_filter.mp (mem_filter.mp p.property).1).2).2,
      mem_visible.mp (mem_filter.mp p.property).2⟩
  choose q hq using fun p : S => r.next_private crit nar le all (prop p).1 (prop p).2
  have inj : Function.Injective q := by
    intro p w eq
    exact Subtype.ext ((hq w).2.2 _ (prop p).1 (prop p).2 (eq ▸ (hq p).2.1))
  have sub : univ.image q ⊆
      (univ.filter fun z => j ∈ spare G F v z).filter fun z => k ∈ ports G F v j z := by
    intro z hz
    obtain ⟨p,_,rfl⟩ := mem_image.mp hz
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,(hq p).1⟩,
      mem_filter.mpr ⟨mem_univ _,p.val,(prop p).1,(prop p).2,(hq p).2⟩⟩
  have pay := card_le_card sub
  rw [card_image_of_injective _ inj,card_univ,Fintype.card_coe] at pay
  exact pay

theorem FourFrame.lock_count (r : FourFrame G F v) (crit : EdgeCritical G 5)
    (nar : Narrow G F) (le : F ≤ G) (all : ∀ k, Center F v k) (j : Fin 4) :
    (univ.filter fun p => j ∈ lockLabels G F v p).card ≤
    (univ.filter fun q => j ∈ spare G F v q).card := by
  have pay := sum_le_sum (s := univ) fun k _ => r.ports_injection crit nar le all j k
  rw [double_incidences _ (visible F v),double_incidences _ (ports G F v j)] at pay
  let A := univ.filter fun p => j ∈ lockLabels G F v p
  let B := univ.filter fun q => j ∈ spare G F v q
  have two (p : V) (hp : p ∈ A) : (visible F v p).card = 2 :=
    Locked.visible_two (mem_filter.mp (mem_filter.mp hp).2).2
  have bound : (∑ _ ∈ A, 2) ≤ ∑ _ ∈ B, 2 :=
    le_trans (sum_congr rfl two).symm.le
      (pay.trans (sum_le_sum fun q _ => ports_bound G F v j q))
  rw [sum_const,sum_const,smul_eq_mul,smul_eq_mul] at bound
  change A.card ≤ B.card
  omega

theorem FourFrame.spare_total (r : FourFrame G F v) (crit : EdgeCritical G 5)
    (nar : Narrow G F) (le : F ≤ G) (all : ∀ k, Center F v k) :
    (∑ p, (lockLabels G F v p).card) ≤ ∑ p, (spare G F v p).card := by
  have total := sum_le_sum (s := univ) fun j _ => r.lock_count crit nar le all j
  rw [double_incidences univ (lockLabels G F v),double_incidences univ (spare G F v)] at total
  exact total

end Erdos917
