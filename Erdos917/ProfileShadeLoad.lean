import Erdos917.ProfileOpenView

/-!
# A row-dependent lower bound for each nonempty reversed color class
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

/-- The degree allowance left after accounting for the columns missed by the row. -/
noncomputable def rowGap (G : SimpleGraph V) (A B : Finset V) (x : V) (q : ℝ) : ℝ :=
  A.card*q+((hits G B x).card:ℝ)-B.card

theorem Parts.rowGap_pos (s : Parts G A B C O q θ r) (ax : x ∈ A) :
    0 < rowGap G A B x q := by
  unfold rowGap
  linarith only [s.deg_A ax,Nat.cast_nonneg (α := ℝ) r]

theorem Parts.rowGap_sum (s : Parts G A B C O q θ r) (ax : x ∈ A) :
    A.card*q+r < rowGap G A B x q + rowGap G A C x q := by
  unfold rowGap
  have e := s.row_hits ax
  rw [parts_union s,Nat.cast_add] at e
  linarith only [e,s.side,s.other]

theorem View.shade_load (v : View G A D H r x y f) (s : Parts G A B C O q θ r)
    (t : Tints G x f r {i,j}) (di : i ≠ 4) (zc : z ∈ C) (zi : f z = i) :
    rowGap G A B x q + (A.card:ℝ) - (hits G A z).card < ((group B f j).card:ℝ) := by
  have few : (hits G (B \ group B f j) z ∩ hits G B x).card ≤ r := by
    have small := t.rare B
    rw [← offPair_card] at small
    refine le_trans (card_le_card ?_) small
    intro u m
    obtain ⟨uz,ux⟩ := mem_inter.mp m
    obtain ⟨ub,ne⟩ := mem_sdiff.mp (hits_sub uz)
    refine mem_filter.mpr ⟨ub,(hits_iff.mp ux).2,?_⟩
    intro h
    rcases mem_insert.mp h with hi|hj
    · exact v.no_other (by rw [v.conflict]; exact di.symm) (hits_iff.mp uz).2 zi hi
    · exact ne (group_eq.mpr ⟨ub,mem_singleton.mp hj⟩)
  have low : ((hits G (B \ group B f j) z ∩ hits G B x).card:ℝ) ≤ r :=
    Nat.cast_le.mpr few
  have meet := meet_size (U := hits G (B \ group B f j) z) (W := hits G B x)
    (hits_sub.trans sdiff_subset) hits_sub
  unfold rowGap
  linarith only [low,meet,s.flip.deg_B zc,hits_restore G (group B f j) B z]

theorem Parts.shade_load (s : Parts G A B C O q θ r) (ax : x ∈ A) (c : Dye G x y r f)
    (t : Tints G x f r {i,j}) (di : i ≠ 4) (zc : z ∈ C) (zi : f z = i) :
    rowGap G A B x q < ((group B f j).card:ℝ) := by
  have v := s.open_view ax c
  linarith only [v.shade_load s t di zc zi,hits_le G A z]

end Erdos917.Profile
