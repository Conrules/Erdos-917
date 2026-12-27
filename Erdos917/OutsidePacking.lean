import Erdos917.OutsideForcing

/-!
# Packing disjoint induced matchings until they cover a positive fraction
-/

namespace Erdos917.Avoiding
open Finset SimpleGraph EdgeRows Rooted
open scoped Classical

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {m k : ℕ}

/-- Each step adds all endpoints of one induced matching with more
than m edges. Different steps may have edges between their vertex sets. -/
inductive Packed (G : SimpleGraph V) (m : ℕ) : Finset V → Prop where
  | empty : Packed G m ∅
  | add {S : Finset V} (prev : Packed G m S) {i : ℕ} (large : m < i)
      {f g : Fin i → V} (matching : InducedMatching G f g)
      (new : ∀ j, f j ∉ S ∧ g j ∉ S) :
      Packed G m ((S ∪ univ.image f) ∪ univ.image g)

theorem maximal_packing (G : SimpleGraph V) (m : ℕ) :
    ∃ S, Packed G m S ∧ MatchingBound (without G S) m := by
  let A := (univ : Finset V).powerset.filter (Packed G m)
  have mem {S : Finset V} (p : Packed G m S) : S ∈ A :=
    mem_filter.mpr ⟨mem_powerset.mpr (subset_univ S),p⟩
  obtain ⟨S,hs,best⟩ := exists_max_image A card ⟨∅,mem .empty⟩
  have pack : Packed G m S := (mem_filter.mp hs).2
  refine ⟨S,pack,?_⟩
  intro i f g matching
  by_contra! large
  obtain ⟨h,off⟩ := matching_restrict.mp matching
  let U := (S ∪ univ.image f) ∪ univ.image g
  have cap : U.card ≤ S.card := best U (mem (.add pack large h off))
  have small : S ⊆ U := (subset_union_left.trans subset_union_left)
  have eq : S = U := eq_of_subset_of_card_le small cap
  let j : Fin i := ⟨0,by omega⟩
  apply (off j).1
  rw [eq]
  exact mem_union_left _ (mem_union_right _ (mem_image_of_mem f (mem_univ j)))

theorem packing [Nonempty V] [DecidableRel G.Adj]
    (crit : EdgeCritical G 5) (high : MatchingBound G k)
    {ε δ : ℝ} (pos : 0 < ε) (dp : 0 < δ) (eq : δ = (ε/4)^3/8)
    (size : 2 < δ*Fintype.card V)
    (small : (m:ℝ)*(1+k) ≤ δ^2/900*Fintype.card V)
    (dense : (1/4+ε)*(Fintype.card V:ℝ)^2 ≤ G.edgeFinset.card) :
    ∃ S : Finset V, Packed G m S ∧ min δ (ε/4)*Fintype.card V < S.card := by
  obtain ⟨S,p,low⟩ := maximal_packing G m
  refine ⟨S,p,?_⟩
  by_contra! few
  have a := few.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _))
  have b := few.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg _))
  exact not_lt.mpr dense (finite_upper crit low high pos dp eq size a b small)

end Erdos917.Avoiding
