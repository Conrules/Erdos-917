import Erdos917.MissStars

/-!
# Every label occurs at a vertex with at least ten terminal charges
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {v : Fin 4 → V}
    {x y z p q : V} {i j k l : Fin 4} {f : V → Fin 5} {g : Fin 4 → Fin 5}

noncomputable def missedCenters (G F : SimpleGraph V) (v : Fin 4 → V) (z : V) (j : Fin 4) :=
  univ.filter fun k => j ∉ stopLabels G F v z k

@[simp] theorem mem_missedCenters : k ∈ missedCenters G F v z j ↔ j ∉ stopLabels G F v z k := by
  simp [missedCenters]

theorem missed_total (G F : SimpleGraph V) (v : Fin 4 → V) (z : V) :
    (∑ j, (missedCenters G F v z j).card) + stopCount G F v z = 16 := by
  have s (k : Fin 4) : (∑ j, if j ∉ stopLabels G F v z k then 1 else 0) +
      (stopLabels G F v z k).card = 4 := by
    rw [← card_filter]
    have val := card_filter_add_card_filter_not (s:=univ)
      (fun j => j ∈ stopLabels G F v z k)
    simp only [card_univ,Fintype.card_fin] at val
    rw [show univ.filter (fun j => j ∈ stopLabels G F v z k) = stopLabels G F v z k by
      ext; simp] at val
    omega
  unfold missedCenters stopCount
  simp only [card_filter]
  rw [sum_comm,← sum_add_distrib]
  simp only [s,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]

theorem FourFrame.missed_self (r : FourFrame G F v) (crit : EdgeCritical G 5)
    (pair : Coupled G F) (le : F ≤ G) (all : ∀ a, Center F v a) (z : V) (j : Fin 4) :
    j ∈ missedCenters G F v z j := by
  apply mem_missedCenters.mpr
  intro m
  obtain ⟨x,t,h⟩ := mem_stopLabels.mp m
  exact (h.source t r crit pair all le).diff rfl

theorem FourFrame.missed_small (r : FourFrame G F v) (crit : EdgeCritical G 5)
    (pair : Coupled G F) (le : F ≤ G) (all : ∀ a, Center F v a)
    (high : 10 ≤ stopCount G F v z) :
    ∑ j, Terminal.weight (missedCenters G F v z) j ≤ 2 := by
  have h (j : Fin 4) : Terminal.weight (missedCenters G F v z) j + 1 =
      (missedCenters G F v z j).card :=
    Nat.sub_add_cancel (card_pos.mpr ⟨j,r.missed_self crit pair le all z j⟩)
  have s := sum_congr (s₁:=univ) rfl fun j _ => h j
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at s
  have := missed_total G F v z
  omega

theorem FourFrame.hit_each (r : FourFrame G F v) (crit : EdgeCritical G 5)
    (pair : Coupled G F) (le : F ≤ G) (all : ∀ a, Center F v a)
    (high : 10 ≤ stopCount G F v z) (j : Fin 4) :
    ∃ k x, ChainTarget G F v k x ∧ QuickHit G F v k x z j := by
  obtain ⟨k,out⟩ := Terminal.proper (r.missed_small crit pair le all high) j
  exact ⟨k,mem_stopLabels.mp (by simpa only [mem_missedCenters,not_not] using out)⟩

theorem FourFrame.hidden_all (r : FourFrame G F v) (crit : EdgeCritical G 5)
    (pair : Coupled G F) (le : F ≤ G) (all : ∀ a, Center F v a)
    (high : 10 ≤ stopCount G F v z) : labels F v z = univ := by
  apply eq_univ_of_forall
  intro j
  obtain ⟨k,x,t,h⟩ := r.hit_each crit pair le all high j
  exact (h.source t r crit pair all le).miss

end Erdos917
