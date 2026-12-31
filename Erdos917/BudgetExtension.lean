import Erdos917.BudgetObstruction

/-!
# A matching that covers the internal cover and the prescribed number of external witnesses
-/

namespace Erdos917.Budget
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} {G F : SimpleGraph V} {a b c x y p q : V}
    {A B U W S T P Q : Finset V} {d r i j : ℕ} {f g : V → V}
    {K L R X Y C : Finset V} {n k t : ℕ}

variable [Fintype V]

/-- The internal cover and the external vertices D share one matching.
The degree threshold for the external vertices is evaluated at i+1. -/
structure Extension (G : SimpleGraph V) (a : V) (A U : Finset V) (d r i : ℕ)
    (D : Finset V) (f : V → V) : Prop where
  size : D.card + i = U.card
  outside : ∀ p ∈ D, p ∉ A ∧ p ≠ a ∧ ¬G.Adj a p ∧
    Low G A p d 1 (allowanceAt d r (A \ U).card (i+1))
  pairing : Pairing G ((A \ U) ∪ D) U f

theorem Largest.extend (h : Largest G a A U d r i) (old : CoverMatch G A U f) :
    ∃ D g, Extension G a A U d r i D g := by
  have cap := h.toAdmissible.cap old
  have part := card_sdiff_add_card_eq_card old.stable.sub
  have enough : (A \ U).card ≤ A.card-i := by omega
  obtain ⟨X,sub,keep,count,g,pair⟩ := h.demand.precise pool_internal (pairing_cover old) enough
  refine ⟨X \ (A \ U),g,?_,?_,pair.restrict (union_subset sub sdiff_subset)⟩
  · have k := card_sdiff_add_card_eq_card sub
    omega
  · intro p hp
    obtain ⟨x,no⟩ := mem_sdiff.mp hp
    exact (pool_iff.mp (keep x)).resolve_left no

omit [Fintype V] in
theorem low_full_iff : Low G A p 1 1 i ↔ degreeOn G A p + 1 ≤ 2*i := by
  unfold Low
  omega

theorem full_pool : p ∈ pool G a A U 1 1 i ↔
    p ∈ A \ U ∨ (p ∉ A ∧ p ≠ a ∧ ¬G.Adj a p ∧ degreeOn G A p + 1 ≤ 2*i) := by
  rw [pool_iff,low_full_iff]
  simp [allowanceAt]

omit [Fintype V] in
theorem Extension.degree {D : Finset V} (h : Extension G a A U 1 1 i D f)
    (hp : p ∈ D) : degreeOn G A p ≤ 2*i+1 := by
  have l := low_full_iff.mp (h.outside _ hp).2.2.2
  simp only [allowanceAt,Nat.sub_self,Nat.zero_mul,Nat.add_zero,Nat.one_mul] at l
  omega

end Erdos917.Budget
