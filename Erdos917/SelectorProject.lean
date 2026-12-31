import Erdos917.SelectorGraph

/-!
# Projecting independent sets to rows with private choices
-/

namespace Erdos917.Selector
open Finset SimpleGraph
open scoped Classical

noncomputable section

open Draw Charge

variable {V I : Type*} [Fintype V] [LinearOrder I] {A N : V → Finset V}
  {R : V → V → Finset V} {f : I → V} {W : Finset V} {m : ℝ}
  [Fintype I] {sym : ∀ x z, R x z = R z x} {U : Finset (Spot I (core A f))}

theorem same_row (free : (copies A sym f (core A f)).free U)
    {p q : Spot I (core A f)} (hp : p ∈ U) (hq : q ∈ U) (eq : row p = row q) : p = q := by
  by_contra ne
  exact free p hp q hq ⟨ne,Or.inl (mem_link.mpr
    ⟨on_core p _,on_core q _,Or.inl eq⟩)⟩

theorem no_conflict (off : ∀ x, R x x = ∅)
    (free : (copies A sym f (core A f)).free U)
    {p q : Spot I (core A f)} (hp : p ∈ U) (hq : q ∈ U) :
    f p.1 ∉ R (row p) (row q) := by
  intro hit
  by_cases e : p = q
  · subst q
    simp [off] at hit
  exact free p hp q hq ⟨e,Or.inl (mem_link.mpr
    ⟨on_core p _,on_core q _,Or.inr hit⟩)⟩

theorem project (sub : ∀ x, A x ⊆ N x) (off : ∀ x, R x x = ∅)
    (small : Capacity N R I m) (free : (copies A sym f (core A f)).free U) :
    (U.card:ℝ) ≤ m := by
  let T := U.image row
  let b (x : V) := decide (x ∈ T)
  have inject : Set.InjOn row (↑U : Set (Spot I (core A f))) :=
    fun _ hp _ hq eq => same_row free hp hq eq
  have inside : T ⊆ chosen (core N f) (tests N R f) b := by
    intro x hx
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,fun i => sub _ (on_core p i)⟩,
      by simp [b,hx],p.1,?_⟩
    intro z hz
    have out : z ∉ T := by
      intro mem
      obtain ⟨q,hq,rfl⟩ := mem_image.mp mem
      exact no_conflict off free hp hq (mem_filter.mp hz).2
    simp [b,out]
  have eq : T.card = U.card := card_image_of_injOn inject
  rw [← eq]
  exact (Nat.cast_le.mpr (card_le_card inside)).trans (small f b)

end

end Erdos917.Selector
