import Erdos917.ProfileSelective

/-!
# Thresholds for common neighbors and the sum of all missing degree tails
-/

namespace Erdos917.Profile
open Finset
open scoped Classical

open SimpleGraph ColumnElim

variable {V : Type*} {G : SimpleGraph V} {A B C O : Finset V} {x y : V}
  {f : V → Fin 5} {r k d h g : ℕ} {b : B} {a : A}
  {q θ β : ℝ} {i j : Fin 5}

/-- Columns missing at most h vertices of C. -/
noncomputable def scope (G : SimpleGraph V) (B C : Finset V) (h : ℕ) : Finset V :=
  B.filter fun v => C.card - (near G C v).card ≤ h

/-- Number of columns missing more than h vertices of C. -/
noncomputable def tailSize (G : SimpleGraph V) (B C : Finset V) (h : ℕ) : ℕ :=
  (univ.filter fun v : B => h < C.card - (near G C v.val).card).card

theorem scope_sub : scope G B C h ⊆ B := filter_subset _ _

theorem scope_add_tail (G : SimpleGraph V) (B C : Finset V) (h : ℕ) :
    (scope G B C h).card + tailSize G B C h = B.card := by
  let P (v : B) := C.card - (near G C v.val).card ≤ h
  have size : (univ.filter P).card = (scope G B C h).card := by
    apply card_bij (fun v _ => v.val)
    · exact fun v hv => mem_filter.mpr ⟨v.property,(mem_filter.mp hv).2⟩
    · exact fun _ _ _ _ e => Subtype.ext e
    · intro v hv
      obtain ⟨e,z⟩ := mem_filter.mp hv
      exact ⟨⟨v,e⟩,mem_filter.mpr ⟨mem_univ _,z⟩,rfl⟩
  rw [← size]
  simpa only [P,not_le,tailSize,card_univ,Fintype.card_coe] using
    card_filter_add_card_filter_not (s := univ) P

theorem tail_antitone (G : SimpleGraph V) (B C : Finset V) :
    Antitone (tailSize G B C) := by
  intro i j hij
  apply card_le_card
  intro v hv
  exact mem_filter.mpr ⟨mem_univ _,lt_of_le_of_lt hij (mem_filter.mp hv).2⟩

theorem tail_sum (G : SimpleGraph V) (B C : Finset V) :
    ((∑ h ∈ range C.card, tailSize G B C h : ℕ) : ℝ) = vacancies G B C := by
  have pieces (v : B) :
      ((range C.card).filter fun h => h < C.card - (near G C v.val).card) =
      range (C.card - (near G C v.val).card) := by
    ext h
    simp only [mem_filter,mem_range]
    omega
  unfold tailSize vacancies
  simp only [card_filter]
  rw [sum_comm,Nat.cast_sum]
  apply sum_congr rfl
  intro v _
  have le : (near G C v.val).card ≤ C.card :=
    (card_le_univ _).trans (Fintype.card_coe C).le
  rw [← card_filter,pieces,card_range,Nat.cast_sub le]

theorem linked_scopes (room : h+g+r < C.card) (u : scope G B C h)
    (v : scope G B C g) : Linked G C r u.val v.val := by
  have x : C.card - (near G C u.val).card ≤ h := (mem_filter.mp u.property).2
  have y : C.card - (near G C v.val).card ≤ g := (mem_filter.mp v.property).2
  apply linked_of_sum
  omega

theorem unlinked_le_tail (room : h+g+r < C.card) (u : scope G B C h) :
    (unlinked G B C r u.val).card ≤ tailSize G B C g := by
  apply card_le_card
  intro v hv
  refine mem_filter.mpr ⟨mem_univ _,lt_of_not_ge fun hit => ?_⟩
  exact (mem_filter.mp hv).2 (linked_scopes room u ⟨v.val,mem_filter.mpr ⟨v.property,hit⟩⟩)

theorem Parts.tail_price [Fintype V] (p : Parts G A B C O q β r)
    (crit : EdgeCritical G 5) (bound : 5*k+1 ≤ r)
    (le : h ≤ g) (room : h+g+r < C.card) (b : scope G B C h)
    (ha : a ∈ retain G A (scope G B C h) k b)
    (left : θ ≤ β) (right : θ ≤ 1-β) (vis : q*relative G A q b.val ≤ θ)
    (pay : (B.card:ℝ) + tailSize G B C g ≤ A.card*q + (near G B a.val).card) :
    Subrect G A B A (scope G B C h) O r (r+tailSize G B C g) b a :=
  p.selective crit bound ha left right vis scope_sub
    (linked_scopes (g := h) (by omega) b) (unlinked_le_tail room b) pay

end Erdos917.Profile
