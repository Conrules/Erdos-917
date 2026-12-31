import Erdos917.ProfilePartition

/-!
# Counting selected points and ordered pairs in a finite set
-/

namespace Erdos917.Region
open Finset
open scoped Classical

open SimpleGraph Profile

variable {V : Type*} {G : SimpleGraph V} {U S T A B C W : Finset V}
  {x y z u v w : V} {r b c d k : ℕ} {f : V → Fin 5} {L : V → V → Prop}

noncomputable def tally {X : Type*} (S : Finset X) (p : X → Prop) :=
  (S.filter p).card

theorem tally_mono {p q : V → Prop} (sub : S ⊆ T) (h : ∀ x ∈ S, p x → q x) :
    tally S p ≤ tally T q := by
  apply card_le_card
  intro x hx
  obtain ⟨m,hx⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨sub m,h x m hx⟩

theorem tally_le (S : Finset V) (p : V → Prop) : tally S p ≤ S.card :=
  card_filter_le _ _

theorem select {p : V → Prop} (h : tally S p < S.card) :
    ∃ x ∈ S, ¬p x := by
  obtain ⟨x,m,skip⟩ := exists_mem_notMem_of_card_lt_card h
  exact ⟨x,m,fun he => skip (mem_filter.mpr ⟨m,he⟩)⟩

theorem tally_split (S : Finset V) (p : V → Prop) :
    tally S p + tally S (fun x => ¬p x) = S.card :=
  by
    have e := card_filter_add_card_filter_not (s := S) p
    have h : tally S (fun x => ¬p x) = (S.filter fun x => ¬p x).card := by
      unfold tally
      congr 1
      ext z
      simp
    rw [h]
    exact e

theorem tally_cover {p q a : V → Prop} (h : ∀ x ∈ S, p x → q x ∨ a x) :
    tally S p ≤ tally S q + tally S a := by
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro x hx
  obtain ⟨m,hx⟩ := mem_filter.mp hx
  rcases h x m hx with h' | h'
  · exact mem_union_left _ (mem_filter.mpr ⟨m,h'⟩)
  · exact mem_union_right _ (mem_filter.mpr ⟨m,h'⟩)

theorem tally_or (S : Finset V) (p q : V → Prop) :
    tally S (fun x => p x ∨ q x) ≤ tally S p + tally S q :=
  tally_cover fun _ _ h => h

theorem tally_union {X : Type*} {p : V → Prop} {F : Finset X} {R : X → V → Prop}
    (h : ∀ y ∈ S, p y → ∃ x ∈ F, R x y) :
    tally S p ≤ ∑ x ∈ F, tally S (R x) := by
  unfold tally
  refine le_trans ?_ (card_biUnion_le (s := F) (t := fun x => S.filter (R x)))
  apply card_le_card
  intro y hy
  obtain ⟨m,hy⟩ := mem_filter.mp hy
  obtain ⟨x,xm,r⟩ := h y m hy
  exact mem_biUnion.mpr ⟨x,xm,mem_filter.mpr ⟨m,r⟩⟩

theorem tally_any {X : Type*} {p : V → Prop} {F : Finset X} {R : X → V → Prop}
    (h : ∀ y ∈ S, p y → ∃ x ∈ F, R x y)
    (bounds : ∀ x ∈ F, tally S (R x) ≤ b) :
    tally S p ≤ F.card * b := by
  apply (tally_union h).trans
  simpa using (sum_le_sum bounds : (∑ x ∈ F, tally S (R x)) ≤ ∑ _ ∈ F, b)

theorem tally_flip {X : Type*} (F : Finset X) (S : Finset V) (R : X → V → Prop) :
    (∑ x ∈ F, tally S (R x)) = ∑ y ∈ S, tally F (fun x => R x y) := by
  simp only [tally,card_filter]
  exact sum_comm

theorem tally_mark (S : Finset V) (f : V → ℕ) (b : ℕ) :
    tally S (fun x => b < f x) * b ≤ ∑ x ∈ S, f x := by
  let B := S.filter fun x => b < f x
  calc
    _ = ∑ _ ∈ B, b := by
      rw [sum_const,smul_eq_mul]
      unfold tally B
      congr 2
      ext z
      simp
    _ ≤ ∑ x ∈ B, f x := sum_le_sum fun _ h => (mem_filter.mp h).2.le
    _ ≤ _ := sum_le_sum_of_subset (filter_subset _ _)

theorem tally_pile {X : Type*} {F : Finset X} {R : X → V → Prop}
    (large : ∀ x ∈ F, b ≤ tally S (R x))
    (small : ∀ y ∈ S, tally F (fun x => R x y) ≤ c) :
    F.card * b ≤ S.card * c := by
  have h : (∑ _ ∈ F, b) ≤ ∑ x ∈ F, tally S (R x) := sum_le_sum large
  rw [tally_flip] at h
  simpa using h.trans (sum_le_sum small)

end Erdos917.Region
