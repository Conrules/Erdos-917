import Erdos917.ProfileContactPlan

/-!
# Trading discarded rows for a smaller unknown degree
-/

namespace Erdos917.Profile
open Finset
open scoped Classical

open SimpleGraph Region

variable {V : Type*} {G : SimpleGraph V}
  {A B C O U W R L P Q X Y X₀ Y₀ : Finset V} {u v x y z p a b : V}
  {r k h s n d α μ : ℕ} {q θ β δ E τ η : ℝ}
  {w : V} {F : V → V → V → Fin 5} {f : V → Fin 5}
  {Ω : ℝ} {κ ν : ℕ}
  {D H X₁ Y₁ : Finset V} {i j : Fin 5} {M m l t g : ℝ}
  {T : Finset (V × V)} {K : Finset V} {ω : V × V → ℝ} {ϕ : V → ℝ}
  {Z : V → Finset V} {L₀ : V → Prop}
  {J : Finset V} {α₀ β₀ ρ ε : ℝ} {e : V × V}

/-- A coefficient above one permits more discarded rows in exchange for
a proportional improvement at every remaining contact. -/
structure ScaledCut (G : SimpleGraph V) (A U P J : Finset V) (t : ℝ) : Prop where
  inside : J ⊆ A
  positive : 0 ≤ t
  optimal : ∀ D ⊆ A, t*(sheltered G A U P D).card+J.card ≤
    t*(sheltered G A U P J).card+D.card

theorem scaled_cut (G : SimpleGraph V) (A U P : Finset V) (pt : 0 ≤ t) :
    ∃ J, ScaledCut G A U P J t := by
  obtain ⟨J,inJ,opt⟩ := exists_max_image A.powerset
    (fun D => t*(sheltered G A U P D).card-D.card)
    ⟨∅,mem_powerset.mpr (empty_subset _)⟩
  refine ⟨J,mem_powerset.mp inJ,pt,fun D md => ?_⟩
  linarith only [opt D (mem_powerset.mpr md)]

theorem ScaledCut.size (c : ScaledCut G A U P J t) :
    (J.card:ℝ) ≤ t*U.card := by
  have h := c.optimal ∅ (empty_subset _)
  rw [card_empty,Nat.cast_zero] at h
  have sub : ((sheltered G A U P J).card:ℝ) ≤ U.card :=
    Nat.cast_le.mpr (card_le_card sheltered_sub)
  linarith only [h,mul_le_mul_of_nonneg_left sub c.positive,
    mul_nonneg c.positive (Nat.cast_nonneg (α := ℝ) (sheltered G A U P ∅).card)]

theorem ScaledCut.remaining (c : ScaledCut G A U P J t) (inP : p ∈ P) :
    t*(hits G (U \ sheltered G A U P J) p).card+(hits G A p).card ≤ (A.card:ℝ) := by
  let D := J ∪ (A \ hits G A p)
  let K := sheltered G A U P J
  have own := c.optimal D (union_subset c.inside sdiff_subset)
  have small : K ⊆ sheltered G A U P D := sheltered_mono subset_union_left
  have large : hits G U p ⊆ sheltered G A U P D := sheltered_hits inP subset_union_right
  have extra : hits G (U \ K) p ⊆ hits G U p \ K := by
    intro v vm
    obtain ⟨u,vp⟩ := hits_iff.mp vm
    obtain ⟨u',ne⟩ := mem_sdiff.mp u
    exact mem_sdiff.mpr ⟨hits_iff.mpr ⟨u',vp⟩,ne⟩
  have dj : Disjoint K (hits G (U \ K) p) :=
    disjoint_left.mpr fun v vk vp => (mem_sdiff.mp (extra vp)).2 vk
  have inc := card_le_card (union_subset small (extra.trans (sdiff_subset.trans large)))
  rw [card_union_of_disjoint dj] at inc
  have count : (K.card:ℝ)+(hits G (U \ K) p).card ≤ (sheltered G A U P D).card := by
    exact_mod_cast inc
  have size : ((A \ hits G A p).card:ℝ)+(hits G A p).card = A.card := by
    exact_mod_cast card_sdiff_add_card_eq_card (show hits G A p ⊆ A from hits_sub)
  have bound : (D.card:ℝ) ≤ J.card+((A \ hits G A p).card:ℝ) := by
    exact_mod_cast (show D.card ≤ J.card+(A \ hits G A p).card from card_union_le _ _)
  change t*(hits G (U \ K) p).card+(hits G A p).card ≤ (A.card:ℝ)
  change _ ≤ t*K.card+D.card at own
  linarith only [mul_le_mul_of_nonneg_left count c.positive,own,bound,size]

end Erdos917.Profile
