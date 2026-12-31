import Erdos917.ProfileData
import Erdos917.PinCount

/-!
# Omitting both orientations of exceptional edges
-/

namespace Erdos917.Profile
open Finset
open scoped Classical

open SimpleGraph ColumnElim

variable {V : Type*} {G : SimpleGraph V} {A B C O : Finset V} {x y : V}
  {f : V → Fin 5} {r μ g : ℕ}
  {seen large : B → Prop} {b : B} {a : A}
  {E : B → Prop} {R : Finset V} {M : B → Finset A}
  {F : B → A → V → Fin 5}
  {a₀ q θ β w : ℝ}
  {P Q : Finset (Fin 5)} {k : ℕ} {i j d l : Fin 5}

variable [Fintype V]

noncomputable def retain (G : SimpleGraph V) (A B : Finset V) (k : ℕ) (b : B) :=
  (adjCols G A B b).filter fun a =>
    ¬ Exceptional G G.Adj k a.val b.val ∧ ¬ Exceptional G G.Adj k b.val a.val

theorem retain_sub (b : B) : retain G A B k b ⊆ adjCols G A B b := filter_subset _ _

omit [Fintype V] in
theorem missed_total (sub : ∀ b, M b ⊆ adjCols G A B b) :
    missedMarks (adjCols G A B) M =
    ((univ.filter fun t : B × A => t.2 ∈ adjCols G A B t.1 ∧ t.2 ∉ M t.1).card : ℝ) := by
  let W (b : B) := adjCols G A B b \ M b
  have eq : (univ.filter fun t : B × A => t.2 ∈ adjCols G A B t.1 ∧ t.2 ∉ M t.1).card =
      ∑ b, (W b).card := by
    rw [card_filter,Fintype.sum_prod_type]
    apply sum_congr rfl
    intro b _
    rw [← card_filter]
    congr 1
    ext a
    simp [W]
  rw [eq,Nat.cast_sum]
  apply sum_congr rfl
  intro b _
  unfold W
  rw [card_sdiff_of_subset (sub b),Nat.cast_sub (card_le_card (sub b))]

theorem missed_orientations (G : SimpleGraph V) (A B : Finset V) (k : ℕ) :
    missedMarks (adjCols G A B) (retain G A B k) ≤
      2 * ((exceptions G G.Adj k).card:ℝ) := by
  let L := univ.filter fun t : B × A => Exceptional G G.Adj k t.2.val t.1.val
  let R := univ.filter fun t : B × A => Exceptional G G.Adj k t.1.val t.2.val
  have le : L.card ≤ (exceptions G G.Adj k).card := by
    apply card_le_card_of_injOn (fun t : B × A => (t.2.val,t.1.val))
    · exact fun t ht => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp ht).2⟩
    · intro t _ u _ he
      exact Prod.ext (Subtype.ext (congrArg Prod.snd he)) (Subtype.ext (congrArg Prod.fst he))
  have re : R.card ≤ (exceptions G G.Adj k).card := by
    apply card_le_card_of_injOn (fun t : B × A => (t.1.val,t.2.val))
    · exact fun t ht => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp ht).2⟩
    · intro t _ u _ he
      exact Prod.ext (Subtype.ext (congrArg Prod.fst he)) (Subtype.ext (congrArg Prod.snd he))
  rw [missed_total (M := retain G A B k) retain_sub,two_mul]
  norm_cast
  apply le_trans _ ((card_union_le L R).trans (Nat.add_le_add le re))
  apply card_le_card
  intro t ht
  obtain ⟨h,skip⟩ := (mem_filter.mp ht).2
  by_cases yes : Exceptional G G.Adj k t.2.val t.1.val
  · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,yes⟩)
  refine mem_union_right _ (mem_filter.mpr ⟨mem_univ _,?_⟩)
  by_contra no
  exact skip (mem_filter.mpr ⟨h,yes,no⟩)

end Erdos917.Profile
