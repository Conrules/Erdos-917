import Erdos917.Cover
import Erdos917.ArcCount

/-!
# Costs of an anchor triangle

For an edge ab, its overlap counts vertices missing both endpoints.
The row loss at a sums the overlaps over all neighbors of a. Equivalently,
it counts missing pairs from the neighbors to the nonneighbors of a.
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] (F : SimpleGraph V)

noncomputable def absent (a : V) : Finset V :=
  univ.filter fun x => ¬F.Adj a x

noncomputable def overlap (a b : V) : ℕ := ((absent F a) ∩ (absent F b)).card

noncomputable def rowLoss (a : V) : ℕ := ∑ x ∈ outNbr F a, overlap F a x

/-- The vertices missing just the first anchor, excluding that anchor itself. -/
noncomputable def shore (a b c : V) : Finset V :=
  univ.filter fun x => x ≠ a ∧ ¬F.Adj a x ∧ F.Adj b x ∧ F.Adj c x

@[simp] theorem mem_absent {x a : V} : x ∈ absent F a ↔ ¬F.Adj a x := by simp [absent]

@[simp] theorem mem_shore {x a b c : V} :
    x ∈ shore F a b c ↔ x ≠ a ∧ ¬F.Adj a x ∧ F.Adj b x ∧ F.Adj c x := by simp [shore]

theorem overlap_symm (a b : V) : overlap F a b = overlap F b a := by
  unfold overlap
  rw [inter_comm]

theorem shore_swap (a b c : V) : shore F a b c = shore F a c b := by
  ext
  simp only [mem_shore,and_comm]

theorem overlap_eq (a b : V) : overlap F a b = lackIn F (absent F a) b := by
  unfold overlap lackIn
  exact congrArg Finset.card (by ext; simp)

theorem rowLoss_eq (a : V) : rowLoss F a = holes F (outNbr F a) (absent F a) := by
  simp only [rowLoss,holes,overlap_eq]

theorem shore_bound (a b c : V) :
    lack F a ≤ (shore F a b c).card + 1 + overlap F a b + overlap F a c := by
  let X := absent F a
  have sub : X ⊆ (shore F a b c ∪ {a}) ∪ (X ∩ absent F b) ∪ (X ∩ absent F c) := by
    intro x hx
    by_cases e : F.Adj c x
    · by_cases f : F.Adj b x
      · by_cases h : x = a
        · exact mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_singleton.mpr h)))
        exact mem_union_left _ (mem_union_left _ (mem_union_left _
          ((mem_shore F).mpr ⟨h,(mem_absent F).mp hx,f,e⟩)))
      exact mem_union_left _ (mem_union_right _ (mem_inter.mpr ⟨hx,(mem_absent F).mpr f⟩))
    exact mem_union_right _ (mem_inter.mpr ⟨hx,(mem_absent F).mpr e⟩)
  refine (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_right
    ((card_union_le _ _).trans (Nat.add_le_add_right ?_ _)) _))
  simpa only [card_singleton] using card_union_le (shore F a b c) {a}

theorem holes_row {A B : Finset V} {a : V}
    (miss : ∀ x ∈ A, ¬F.Adj a x) (adj : ∀ y ∈ B, F.Adj a y) :
    holes F A B ≤ rowLoss F a := by
  rw [rowLoss_eq,holes_reverse]
  exact holes_mono le_rfl (fun _ hy => (mem_outNbr F).mpr (adj _ hy))
    (fun _ hx => (mem_absent F).mpr (miss _ hx))

variable {F} {a b c : V}

theorem shore_anchors (ab : F.Adj a b) (ac : F.Adj a c) (bc : F.Adj b c) :
    Anchors F a b c (shore F a b c) (shore F b a c) := by
  refine ⟨ab,ac,bc,?_,?_,?_,?_⟩
  · exact Set.disjoint_left.mpr fun _ hu hv =>
      ((mem_shore F).mp hu).2.1 ((mem_shore F).mp hv).2.2.1
  · rintro t (rfl | rfl | rfl)
    · exact ⟨fun h => ((mem_shore F).mp h).1 rfl,
        fun h => ((mem_shore F).mp h).2.2.1.ne rfl⟩
    · exact ⟨fun h => ((mem_shore F).mp h).2.2.1.ne rfl,
        fun h => ((mem_shore F).mp h).1 rfl⟩
    · exact ⟨fun h => ((mem_shore F).mp h).2.2.2.ne rfl,
        fun h => ((mem_shore F).mp h).2.2.2.ne rfl⟩
  · exact fun _ hx => ((mem_shore F).mp hx).2.2
  · exact fun _ hx => ((mem_shore F).mp hx).2.2

end Erdos917
