import Erdos917.PairedRows
import Erdos917.DemandShift

/-!
# A degree bound that uses both endpoints of a private edge
-/

namespace Erdos917.Demand
open Finset SimpleGraph
open scoped Classical

variable {V : Type*} [Fintype V] {F G : SimpleGraph V} {x a : V}
    {I U A T X E B D : Finset V} {p : V → V}

theorem pair_budget (w : PrivateBatch G F a A T X p) (le : F ≤ G)
    (ind : ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y)
    (sub : E ⊆ X) (stable : E ⊆ I)
    (dest : ∀ x ∈ E, p x ∈ B) (small : U ⊆ I)
    (sep : Disjoint I B) (out : Disjoint (I ∪ B) D)
    (hx : x ∈ E) :
    (D.card : ℝ)+I.card+E.card+U.card+B.card+6 ≤ cost F 4 x + cost F 4 (p x)+
      (((U \ E ∪ B).filter (F.Adj (p x))).card : ℝ)+(shared F D x (p x)).card := by
  have inc : E.image p ⊆ B := by
    intro z hz
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
    exact dest _ hu
  have left := demand_row_budget F (out.mono_left
    (union_subset_union (Subset.refl I) inc)) x
  have right := demand_row_budget F (out.mono_left
    (union_subset_union small (Subset.refl B))) (p x)
  have inj : Set.InjOn p E := w.inj.mono sub
  rw [card_union_of_disjoint (sep.mono_right inc),card_image_iff.mpr inj,Nat.cast_add] at left
  rw [card_union_of_disjoint (sep.mono_left small),Nat.cast_add] at right
  linarith only [left,right,outside F D x (p x),target_row w le ind sub stable hx,
    witness_row w le U B sub hx]

theorem moved_budget (w : PrivateBatch G F a A T X p) (le : F ≤ G)
    (ind : ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y)
    (sub : E ⊆ X) (targets : E ⊆ U)
    (dest : ∀ x ∈ E, p x ∈ B) (small : U ⊆ I)
    (sep : Disjoint I B) (out : Disjoint (I ∪ B) D)
    (hx : x ∈ E) (c : ℝ) :
    (D.card : ℝ)+I.card+E.card+U.card+B.card-2*c ≤
      moved (fun z => cost F 4 z-c) E p (p x)+
      (((U \ E ∪ B).filter (F.Adj (p x))).card : ℝ)+(shared F D x (p x)).card := by
  rw [moved_at (show Set.InjOn p E from w.inj.mono sub) _ hx]
  linarith only [pair_budget w le ind sub (targets.trans small) dest small sep out hx]

end Erdos917.Demand