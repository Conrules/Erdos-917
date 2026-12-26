import Erdos917.Family
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum

/-!
# The induced minimum-degree test

A second auxiliary assertion asks that every nonempty vertex set
have a vertex of internal degree at most half its size plus a small
multiple of the ambient order. A balanced subgraph of the same grid
construction violates this assertion.

Reference: the proposed subgoal R2.H1.R1.H2 in
[open-math-agents PR 280409](https://github.com/lefttosolve2/open-math-agents/pull/280409/files).
-/

namespace Erdos917
open SimpleGraph Finset Filter
open scoped Classical

variable {n : ℕ} {A I : Type} {G : SimpleGraph (Fin n)}

private theorem twoNeighbors [Fintype I] (S : Finset (Fin n)) (u : Fin n)
    (f g : I → Fin n) (hf : Function.Injective f) (hg : Function.Injective g)
    (ne : ∀ i j, f i ≠ g j)
    (left : ∀ i, f i ∈ S ∧ G.Adj u (f i)) (right : ∀ j, g j ∈ S ∧ G.Adj u (g j)) :
    2 * Fintype.card I ≤ (S.filter (G.Adj u)).card := by
  let B := S.filter (G.Adj u)
  have inj : Function.Injective (Sum.elim f g) := by
    rintro (i | i) (j | j) h
    · exact congrArg Sum.inl (hf h)
    · exact (ne i j h).elim
    · exact (ne j i h.symm).elim
    · exact congrArg Sum.inr (hg h)
  have mem (x : I ⊕ I) : Sum.elim f g x ∈ B := by
    cases x with
    | inl i => exact mem_filter.mpr (left i)
    | inr j => exact mem_filter.mpr (right j)
  have le := Fintype.card_le_of_injective (fun x => (⟨Sum.elim f g x,mem x⟩ : B))
    (fun _ _ he => inj (congrArg Subtype.val he))
  rw [Fintype.card_sum, Fintype.card_coe, ← two_mul] at le
  exact le

/-- Keep only as many grid sites as there are vertices in each of
the two smaller parts. -/
theorem Triple.denseSubset [Fintype I] [Nonempty I]
    (T : Triple G A (Option I)) (e : I ↪ A) :
    ∃ S : Finset (Fin n), S.Nonempty ∧ S.card ≤ 3 * Fintype.card I ∧
      ∀ u ∈ S, 2 * Fintype.card I ≤ (S.filter (G.Adj u)).card := by
  let f (i : I) := T.x (some i)
  let g (i : I) := T.y (some i)
  let h (i : I) := T.z (e i)
  have fi : Function.Injective f := fun _ _ he => Option.some.inj (T.xi he)
  have gi : Function.Injective g := fun _ _ he => Option.some.inj (T.yi he)
  have hi : Function.Injective h := T.zi.comp e.injective
  let S := univ.image f ∪ (univ.image g ∪ univ.image h)
  have mf (i : I) : f i ∈ S := mem_union_left _ (mem_image_of_mem _ (mem_univ i))
  have mg (i : I) : g i ∈ S := mem_union_right _
    (mem_union_left _ (mem_image_of_mem _ (mem_univ i)))
  have mh (i : I) : h i ∈ S := mem_union_right _
    (mem_union_right _ (mem_image_of_mem _ (mem_univ i)))
  obtain ⟨i₀⟩ := ‹Nonempty I›
  refine ⟨S,⟨_,mf i₀⟩,?_,?_⟩
  · refine (card_union_le _ _).trans ((Nat.add_le_add (le_refl _) (card_union_le _ _)).trans ?_)
    rw [card_image_of_injective _ fi,card_image_of_injective _ gi,card_image_of_injective _ hi,
      card_univ]
    omega
  · intro u hu
    rcases mem_union.mp hu with h1 | h2
    · obtain ⟨i,_,rfl⟩ := mem_image.mp h1
      exact twoNeighbors S _ g h gi hi (fun j a => (T.yz _ _).ne)
        (fun j => ⟨mg j,T.xy _ _⟩) (fun a => ⟨mh a,T.xz _ _⟩)
    rcases mem_union.mp h2 with h2 | h3
    · obtain ⟨j,_,rfl⟩ := mem_image.mp h2
      exact twoNeighbors S _ f h fi hi (fun i a => (T.xz _ _).ne)
        (fun i => ⟨mf i,(T.xy _ _).symm⟩) (fun a => ⟨mh a,T.yz _ _⟩)
    · obtain ⟨a,_,rfl⟩ := mem_image.mp h3
      exact twoNeighbors S _ f g fi gi (fun i j => (T.xy _ _).ne)
        (fun i => ⟨mf i,(T.xz _ _).symm⟩) (fun j => ⟨mg j,(T.yz _ _).symm⟩)

/-- The proposed eventual induced low-degree hypothesis. -/
def InducedDegreeHypothesis : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
    ∀ G : SimpleGraph (Fin n), StrictCritical G 6 → ∀ S : Finset (Fin n), S.Nonempty →
      ∃ v ∈ S, ((S.filter (G.Adj v)).card : ℝ) ≤ (S.card : ℝ) / 2 + δ * n

open Grid in
theorem not_inducedDegreeHypothesis : ¬ InducedDegreeHypothesis := by
  intro h
  obtain ⟨N,hN⟩ := eventually_atTop.1 (h (1/128) (by norm_num))
  let t := N + 1
  have ht : 0 < t := Nat.succ_pos _
  let _ := side_nonempty ht
  obtain ⟨n,lo,hi,G,strict,_,⟨T⟩⟩ := family t ht
  have large : N ≤ n := by unfold t at lo; nlinarith
  let e : Side t ↪ Board t := ⟨fun i => (i.1,Fin.castLE (by omega : t ≤ 32*t) i.2),by
    intro i j he
    exact Prod.ext (congrArg (fun z : Board t => z.1) he)
      (Fin.ext (congrArg (fun z : Board t => z.2.val) he))⟩
  obtain ⟨S,ne,cap,deg⟩ := T.denseSubset e
  obtain ⟨v,hv,low⟩ := hN n large G strict S ne
  have high := deg v hv
  rw [card_side] at cap high
  have up : (n : ℝ) ≤ 1824 * (t : ℝ) ^ 2 := by exact_mod_cast hi
  have size : (S.card : ℝ) ≤ 3 * (32 * (t : ℝ) ^ 2) := by exact_mod_cast cap
  have down : 2 * (32 * (t : ℝ) ^ 2) ≤ ((S.filter (G.Adj v)).card : ℝ) := by
    exact_mod_cast high
  have pos : (0 : ℝ) < (t : ℝ) ^ 2 := by positivity
  linarith only [up,size,down,pos,low]

end Erdos917
