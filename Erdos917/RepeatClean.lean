import Erdos917.RepeatFour
import Erdos917.FrameSize

/-!
# One exceptional set for the common coloring and all four singleton cells
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {v : Fin 4 → V}
    {x y z p q : V} {i j k l : Fin 4} {f : V → Fin 5} {g : Fin 4 → Fin 5}

noncomputable def frameExceptions (G F : SimpleGraph V) (v : Fin 4 → V) :=
  univ.filter fun z => (repeats G F v z).Nonempty ∨ z ∈ unframedPairs G F v

theorem frame_exceptions_bound (crit : EdgeCritical G 5) (pair : Coupled G F) (le : F ≤ G)
    (clique : ∀ a b, a ≠ b → F.Adj (v a) (v b)) :
    7 * Fintype.card V + (frameExceptions G F v).card ≤
      4 * (∑ i, lack F (v i)) + (missesThreeOfFour F v).card +
        3 * (missesFour F v).card + 12 := by
  have unit (z : V) :
      (if (repeats G F v z).Nonempty ∨ z ∈ unframedPairs G F v then 1 else 0 : ℕ) ≤
      repeatWeight G F v z + (if z ∈ unframedPairs G F v then 1 else 0 : ℕ) := by
    by_cases hz : z ∈ unframedPairs G F v
    · simp [hz]
    by_cases paid : (repeats G F v z).Nonempty
    · have pos := card_pos.mpr paid
      unfold repeatWeight
      split_ifs <;> omega
    simp [hz,paid]
  have h := sum_le_sum (s:=univ) fun z _ => unit z
  rw [sum_add_distrib,← card_filter,← card_filter,filter_mem_eq_inter,univ_inter] at h
  exact (Nat.add_le_add_left h _).trans
    (by have q := repeat_four_cost crit pair le clique; omega)

theorem frame_few_contacts (hz : z ∉ frameExceptions G F v) (hi : i ∈ labels F v z) :
    (cellContacts G F v z i).card ≤ 1 := by
  by_contra! many
  exact hz (mem_filter.mpr ⟨mem_univ _,Or.inl ⟨i,mem_filter.mpr ⟨hi,many⟩⟩⟩)

theorem FourFrame.short_framed (r : FourFrame G F v) (crit : EdgeCritical G 5)
    (pair : Coupled G F) (le : F ≤ G) (all : ∀ a, Center F v a)
    (hz : z ∉ frameExceptions G F v) (short : (labels F v z).card ≤ 2) :
    z ∈ framePart G F v := by
  by_contra no
  by_cases two : (labels F v z).card = 2
  · exact hz (mem_filter.mpr ⟨mem_univ _,Or.inr (mem_filter.mpr ⟨mem_univ _,two,no⟩)⟩)
  have pos := card_pos.mpr (r.no_blank crit pair le all z)
  obtain ⟨i,lab⟩ := card_eq_one.mp (show (labels F v z).card = 1 by omega)
  have out : z ∉ Set.range v := by
    rintro ⟨j,hi⟩
    exact no (mem_filter.mpr ⟨mem_univ _,j,Or.inl hi.symm⟩)
  exact no (mem_filter.mpr ⟨mem_univ _,i,Or.inr (frame_label_cell (mem_cell.mpr ⟨out,lab⟩))⟩)


end Erdos917
