import Erdos917.RepeatClean

/-!
# Containment of the neighborhoods in each singleton cell
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {v : Fin 4 → V}
    {x y z p q : V} {i j k l : Fin 4} {f : V → Fin 5} {g : Fin 4 → Fin 5}

noncomputable def repeatedAt (G F : SimpleGraph V) (v : Fin 4 → V) (i : Fin 4) :=
  univ.filter fun z => i ∈ repeats G F v z

theorem repeated_total (G F : SimpleGraph V) (v : Fin 4 → V) :
    (∑ i, (repeatedAt G F v i).card) ≤ ∑ z, repeatWeight G F v z := by
  unfold repeatedAt
  simp only [card_filter]
  rw [sum_comm]
  apply sum_le_sum
  intro z _
  rw [← card_filter,filter_mem_eq_inter,univ_inter]
  unfold repeatWeight
  split <;> omega

theorem repeated_cost (crit : EdgeCritical G 5) (pair : Coupled G F) (le : F ≤ G)
    (clique : ∀ a b, a ≠ b → F.Adj (v a) (v b)) :
    7 * Fintype.card V + (∑ i, (repeatedAt G F v i).card) +
        (unframedPairs G F v).card ≤
      4 * (∑ i, lack F (v i)) + (missesThreeOfFour F v).card +
        3 * (missesFour F v).card + 12 := by
  have a := repeated_total G F v
  have b := repeat_four_cost crit pair le clique
  omega

theorem cell_difference {P : Finset V} (sub : P ⊆ cell F v i) (G : SimpleGraph V) :
    (∑ x ∈ P, (outNbr G x \ outNbr F (v i)).card) ≤
      lack F (v i) + P.card * (repeatedAt G F v i).card := by
  have eq (x : V) :
      outNbr G x \ outNbr F (v i) = (absent F (v i)).filter (fun z => G.Adj z x) := by
    ext z
    simp only [mem_sdiff,mem_outNbr,mem_filter,mem_absent]
    exact ⟨fun h => ⟨h.2,h.1.symm⟩,fun h => ⟨h.2.symm,h.1⟩⟩
  have localBound (z : V) (hz : z ∈ absent F (v i)) :
      (P.filter fun x => G.Adj z x).card ≤
      1 + P.card * (if i ∈ repeats G F v z then 1 else 0) := by
    split
    · have := card_filter_le P (fun x => G.Adj z x)
      omega
    next no =>
      have low : (cellContacts G F v z i).card ≤ 1 := by
        by_contra! big
        exact no (mem_filter.mpr ⟨mem_labels.mpr ((mem_absent F).mp hz),big⟩)
      have b : (P.filter fun x => G.Adj z x) ⊆ cellContacts G F v z i := by
        intro p hp
        exact mem_filter.mpr ⟨sub (mem_filter.mp hp).1,(mem_filter.mp hp).2⟩
      have := card_le_card b
      omega
  have bound := sum_le_sum localBound
  rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one,← mul_sum,← card_filter] at bound
  have idx : ((absent F (v i)).filter fun z => i ∈ repeats G F v z) ⊆ repeatedAt G F v i :=
    fun z hz => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hz).2⟩
  simp only [eq,card_filter]
  rw [sum_comm]
  simp only [← card_filter]
  exact bound.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (card_le_card idx)) _)


end Erdos917
