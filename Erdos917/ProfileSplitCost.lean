import Erdos917.ProfileResidualCorners

/-!
# A quantitative lower bound for every split at a row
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

theorem View.shade_sparse (v : View G A D H r x y f)
    (t : Tints G x f r {i,j}) (di : i ≠ 4) :
    SparseTo G (group C f i) (B \ group B f j) (A.card*q-(rowGap G A B x q-r)) := by
  intro z zm
  obtain ⟨zc,zi⟩ := group_eq.mp zm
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
  linarith only [low,meet]

/-- The cost uses both fixed sets, even for a deletion with small reversed classes. -/
noncomputable def splitCost (G : SimpleGraph V) (A B C P Q : Finset V)
    (q θ : ℝ) (r : ℕ) (x : V) : ℝ :=
  P.card*(A.card*θ-(Q.card:ℝ)+(rowGap G A C x q-r)) +
    Q.card*(A.card*(1-θ)-(P.card:ℝ)+(rowGap G A B x q-r))

theorem Pools.split_cost (h : Pools G A B C q θ P Q) (s : Parts G A B C O q θ r)
    (ax : x ∈ A) (c : Dye G x y r f) (t : Tints G x f r {i,j})
    (di : i ≠ 4) (dj : j ≠ 4)
    (sub : group B f j ⊆ P) (other : group C f i ⊆ Q)
    (highB : rowGap G A B x q < ((group B f j).card:ℝ))
    (highC : rowGap G A C x q < ((group C f i).card:ℝ)) :
    splitCost G A B C P Q q θ r x ≤ vacancies G B C := by
  obtain ⟨l,_,_,_,rfl,rfl⟩ := h.carrier
  have e := pooled G B C (A.card*q) l
  have v := s.open_view ax c
  have d := residual_cost e.left e.right sub other e.toC e.toB
    (v.shade_sparse (tints_exchange t) dj) (v.shade_sparse t di)
    (by linarith only [highB,Nat.cast_nonneg (α := ℝ) r])
    (by linarith only [highC,Nat.cast_nonneg (α := ℝ) r])
  rw [s.side,s.other] at d
  unfold splitCost
  linarith only [d]

theorem Pools.clear_split (h : Pools G A B C q θ P Q) (s : Parts G A B C O q θ r)
    (ax : x ∈ A) (c : Dye G x y r f) (t : Tints G x f r {i,j})
    (di : i ≠ 4) (dj : j ≠ 4)
    (sub : group B f j ⊆ P) (other : group C f i ⊆ Q)
    (short : vacancies G B C < splitCost G A B C P Q q θ r x) :
    (∀ u ∈ B, f u ≠ j) ∧ (∀ v ∈ C, f v ≠ i) := by
  rcases le_or_gt ((group B f j).card:ℝ) (rowGap G A B x q) with le|lt
  · exact s.clear_one ax c t di dj le
  rcases le_or_gt ((group C f i).card:ℝ) (rowGap G A C x q) with low|high
  · exact (s.flip.clear_one ax c (tints_exchange t) dj di low).symm
  exact False.elim (not_lt.mpr (h.split_cost s ax c t di dj sub other lt high) short)

end Erdos917.Profile
