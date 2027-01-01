import Erdos917.ProfilePassageRight

/-!
# Using both sets of impossible targets in a single count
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
  {J D₁ D₂ : Finset V} {d₀ : V → ℕ}
  {c₁ c₂ c₃ : V → V} {e : V × V} {ρ ξ ℓ γ : ℝ}
  {j₀ : ℕ} {S₁ S₂ D₀ : Finset V} {w₀ : V}

theorem Passage.joint_excess (h : Passage G A B C O R P Q D q β r d k p y z)
    (cross : ∀ c ∈ C \ Q, A.card*q < ((hits G (B \ P) c).card:ℝ))
    (bm : b ∈ hits G P z) :
    ((hits G P z \ lowColumns G P (C \ Q) r).card:ℝ)+(hits G (C \ Q) b).card ≤ A.card*q := by
  let U := hits G P z \ lowColumns G P (C \ Q) r
  let W := hits G (C \ Q) b
  have ub : U ⊆ B := (sdiff_subset.trans hits_sub).trans h.pair.left
  have wc : W ⊆ C := hits_sub.trans sdiff_subset
  have step : ((U ∪ W).card:ℝ) ≤ A.card*q := by
    apply h.tests.column_bound (h.tested (h.pair.left (hits_sub bm)))
      (four_size _ _ _ _) h.rows h.many (union_subset_union ub wc)
    intro x xm c cm
    rcases mem_union.mp cm with left|right
    · exact h.refuse_left xm left
    · exact h.refuse_right bm xm (wc right) (hits_iff.mp right).2
        (h.tests.parts.margin_q.trans (cross _ (hits_sub right)))
  rw [card_union_of_disjoint (h.tests.parts.shore_disjoint.mono ub wc),Nat.cast_add] at step
  exact step

theorem Passage.remaining (h : Passage G A B C O R P Q D q β r d k p y z)
    (cross : ∀ c ∈ C \ Q, A.card*q < ((hits G (B \ P) c).card:ℝ)) :
    ((hits G P z \ lowColumns G P (C \ Q) r).card:ℝ) ≤
      max (r:ℝ) (Q.card-(D.card:ℝ)-k) := by
  rcases le_or_gt (hits G P z \ lowColumns G P (C \ Q) r).card r with few|many
  · exact (Nat.cast_le.mpr few).trans (le_max_left _ _)
  obtain ⟨b,bm,few⟩ := h.tests.small_fiber (D := D)
    (h.tested (sdiff_subset (hits_sub h.first))) (four_size _ _ _ _)
    ((sdiff_subset.trans hits_sub).trans (h.pair.left.trans subset_union_left)) many
    (fun _ xm _ um => h.refuse_left xm um)
  have bz := sdiff_subset bm
  have c := h.strong.deg_B (h.pair.left (hits_sub bz))
  rw [Nat.cast_add] at c
  have f : ((D ∩ hits G A b).card:ℝ) ≤ r := Nat.cast_le.mpr few
  apply le_trans _ (le_max_right _ _)
  linarith only [c,f,h.joint_excess cross bz,hits_partition G b h.pair.right,hits_le G Q b,
    meet_size (W := hits G A b) h.rows hits_sub]

theorem Passage.left_mass (h : Passage G A B C O R P Q D q β r d k p y z)
    (cross : ∀ c ∈ C \ Q, A.card*q < ((hits G (B \ P) c).card:ℝ))
    (width : (Q.card:ℝ) ≤ D.card+η) (nonneg : 0 ≤ η) :
    A.card*q+k < ((lowColumns G P (C \ Q) r).card:ℝ)+r+η := by
  let U := hits G P z
  let X := lowColumns G P (C \ Q) r
  have a : U ⊆ X ∪ (U \ X) := by
    intro u um
    by_cases v : u ∈ X
    · exact mem_union_left _ v
    · exact mem_union_right _ (mem_sdiff.mpr ⟨um,v⟩)
  have c : (U.card:ℝ) ≤ (X.card:ℝ)+(U \ X).card :=
    by exact_mod_cast (card_le_card a).trans (card_union_le _ _)
  have e : ((U \ X).card:ℝ) ≤ (r:ℝ)+η :=
    (h.remaining cross).trans (max_le (le_add_of_nonneg_right nonneg)
      (by linarith only [width,Nat.cast_nonneg (α := ℝ) r,Nat.cast_nonneg (α := ℝ) k]))
  have l : A.card*q+k < (U.card:ℝ) := by
    unfold U
    linarith only [h.first_mass,hits_le G A z]
  change _ < (X.card:ℝ)+r+η
  linarith only [l,c,e]

end Erdos917.Profile
