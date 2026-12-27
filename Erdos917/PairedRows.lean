import Erdos917.DemandBatch

/-!
# Two row counts for one private edge

The target misses its stable set and all other witnesses. The
witness misses every selected target except possibly its own.
Outside both sets, only common neighbors allow both endpoints
to avoid paying a missing degree.
-/

namespace Erdos917.Demand
open Finset SimpleGraph
open scoped Classical

variable {V : Type*} {F G : SimpleGraph V} {x y a : V}
    {I U A T X E B D : Finset V} {p : V → V}

noncomputable def shared (F : SimpleGraph V) (D : Finset V) (x y : V) :=
  D.filter fun z => F.Adj x z ∧ F.Adj y z

theorem outside (F : SimpleGraph V) (D : Finset V) (x y : V) :
    (D.card : ℝ) ≤ lackIn F D x+(lackIn F D y : ℝ)+(shared F D x y).card := by
  let P := D.filter fun z => ¬F.Adj x z
  let Q := D.filter fun z => ¬F.Adj y z
  have sub : D ⊆ P ∪ Q ∪ shared F D x y := by
    intro z hz
    simp only [P,Q,shared,mem_union,mem_filter,hz]
    tauto
  have raw := (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))
  exact_mod_cast raw

theorem target_row (w : PrivateBatch G F a A T X p) (le : F ≤ G)
    (ind : ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y)
    (sub : E ⊆ X) (stable : E ⊆ I) (hx : x ∈ E) :
    (((I ∪ E.image p).filter (F.Adj x)).card : ℝ) ≤ 1 := by
  have inc : (I ∪ E.image p).filter (F.Adj x) ⊆ {p x} := by
    intro z hz
    obtain ⟨side,e⟩ := mem_filter.mp hz
    rcases mem_union.mp side with hi | him
    · exact (ind x (stable hx) _ hi (le e)).elim
    obtain ⟨u,hu,rfl⟩ := mem_image.mp him
    rw [mem_singleton,w.only u (sub hu) x (w.sub (sub hx)) (le e)]
  have n := card_le_card inc
  rw [card_singleton] at n
  exact_mod_cast n

theorem witness_row (w : PrivateBatch G F a A T X p) (le : F ≤ G)
    (U B : Finset V) (sub : E ⊆ X) (hx : x ∈ E) :
    (((U ∪ B).filter (F.Adj (p x))).card : ℝ) ≤
      (((U \ E ∪ B).filter (F.Adj (p x))).card : ℝ)+1 := by
  have inc : (U ∪ B).filter (F.Adj (p x)) ⊆
      ((U \ E ∪ B).filter (F.Adj (p x))) ∪ {x} := by
    intro z hz
    obtain ⟨side,e⟩ := mem_filter.mp hz
    by_cases he : z ∈ E
    · exact mem_union_right _ (mem_singleton.mpr
        (w.only x (sub hx) z (w.sub (sub he)) (le e.symm)))
    refine mem_union_left _ (mem_filter.mpr ⟨?_,e⟩)
    rcases mem_union.mp side with hu | hb
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hu,he⟩)
    exact mem_union_right _ hb
  have n := (card_le_card inc).trans (card_union_le _ _)
  rw [card_singleton] at n
  exact_mod_cast n

end Erdos917.Demand