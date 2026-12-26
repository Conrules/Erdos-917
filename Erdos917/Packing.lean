import Mathlib.Combinatorics.SimpleGraph.Triangle.Tripartite
import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Edge-disjoint induced matchings

A triple `(x,y,z)` denotes a directed incidence `(x,y)` in the
matching indexed by `z`. The two shores and the set of matching
indices are separate copies of the same type. Inducedness refers
to the original relation. Mathlib's triangle removal lemma implies
a uniform subquadratic bound for the total number of incidences.
-/

namespace Erdos917
open Finset SimpleGraph SimpleGraph.TripartiteFromTriangles
open scoped Classical

variable {V : Type*} {H : V → V → Prop} {T : Finset (V × V × V)}

/-- A packing of induced matchings on a bipartite relation. -/
structure Packing (H : V → V → Prop) (T : Finset (V × V × V)) : Prop where
  present : ∀ ⦃x y z⦄, (x,y,z) ∈ T → H x y
  unique : ∀ ⦃x y z w⦄, (x,y,z) ∈ T → (x,y,w) ∈ T → z = w
  induced : ∀ ⦃x y a b z⦄, (x,y,z) ∈ T → (a,b,z) ∈ T → H x b → x = a ∧ y = b

theorem Packing.explicit (h : Packing H T) : ExplicitDisjoint T where
  inj₀ := fun _ _ _ _ e f => (h.induced e f (h.present e)).1
  inj₁ := fun _ _ _ _ e f => (h.induced e f (h.present f)).2
  inj₂ := fun _ _ _ _ e f => h.unique e f

theorem Packing.noAccidental (h : Packing H T) : NoAccidental T where
  eq_or_eq_or_eq := fun _ _ _ _ _ _ e f g => Or.inl (h.induced f e (h.present g)).1

/-- Projecting away the matching index preserves the number of pairs. -/
theorem Packing.count (h : Packing H T) :
    (T.image (fun e => (e.1,e.2.1))).card = T.card := by
  apply card_image_iff.mpr
  rintro ⟨x,y,z⟩ e ⟨a,b,w⟩ f eq
  change (x,y) = (a,b) at eq
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  rw [h.unique e f]

theorem Packing.trivialBound [Fintype V] (h : Packing H T) : T.card ≤ Fintype.card V ^ 2 := by
  rw [← h.count,sq,← Fintype.card_prod]
  exact card_le_univ _

/-- A uniform form of the induced matching estimate. The number of
available matching labels is exactly the size of a shore. -/
theorem packingBound {ε : ℝ} (he : 0 < ε) :
    ∃ N : ℕ, ∀ {V : Type*} [Fintype V], N ≤ Fintype.card V →
      ∀ {H : V → V → Prop} {T : Finset (V × V × V)}, Packing H T →
        (T.card : ℝ) < ε * Fintype.card V ^ 2 := by
  let d := triangleRemovalBound (ε / 9)
  have hd : 0 < d := triangleRemovalBound_pos (by positivity)
  obtain ⟨N,hN⟩ := exists_nat_gt (1 / d)
  refine ⟨N,?_⟩
  intro V _ hn H T h
  let n : ℝ := Fintype.card V
  have size : 1 / d < n := hN.trans_le (Nat.cast_le.mpr hn)
  have big : 1 < n * d := (div_lt_iff₀ hd).mp size
  have pos : 0 < n := lt_of_le_of_lt (by positivity) size
  let _ := h.explicit
  let _ := h.noAccidental
  by_contra! many
  have far : (graph T).FarFromTriangleFree (ε / 9) := by
    apply farFromTriangleFree
    push_cast
    exact le_trans (le_of_eq (by ring)) many
  have lb := far.le_card_cliqueFinset
  rw [card_triangles,Fintype.card_sum,Fintype.card_sum] at lb
  push_cast at lb
  have ub : (T.card : ℝ) ≤ n ^ 2 := by unfold n; exact_mod_cast h.trivialBound
  have small : d * (n + (n + n)) ^ 3 ≤ n ^ 2 := lb.trans ub
  have gt := mul_lt_mul_of_pos_right big (by positivity : 0 < n ^ 2)
  linarith only [small,gt,show 0 ≤ n ^ 2 from sq_nonneg n]

end Erdos917
