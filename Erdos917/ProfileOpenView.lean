import Erdos917.ProfileAnchors

/-!
# Normalizing a deletion from the large part to an arbitrary vertex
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

theorem Parts.open_row (s : Parts G A B C O q θ r) (ax : x ∈ A)
    (c : Dye G x y r f) (u : A) : f u.val ≠ 1 ∧ f u.val ≠ 2 := by
  obtain ⟨v,z,vu,zu,vp,zp,vz⟩ := s.common_edge (a := ⟨x,ax⟩) c.left u
  have vx : f v.val ≠ 4 := fun e => c.left.avoid (by rw [c.first,← e]; exact vp)
  have zx : f z.val ≠ 4 := fun e => c.left.avoid (by rw [c.first,← e]; exact zp)
  have ne := c.diff vz vx
  have uv := (c.diff vu vx).symm
  have uz := (c.diff zu zx).symm
  have h : f u.val ∉ ({1,2} : Finset (Fin 5)) := by
    rw [pair_of_two vp zp ne c.left.size]
    simp only [mem_insert,mem_singleton,not_or]
    exact ⟨uv,uz⟩
  simpa only [mem_insert,mem_singleton,not_or] using h

theorem Parts.open_view (s : Parts G A B C O q θ r) (ax : x ∈ A)
    (c : Dye G x y r f) : View G A B ∅ r x y f := by
  refine ⟨c.proper,c.first,fun u h => s.open_row ax c ⟨u,h⟩,?_,?_,?_⟩
  · apply le_trans _ (c.right.rare A)
    apply card_le_card
    intro u m
    obtain ⟨hy,ne⟩ := mem_filter.mp m
    exact mem_filter.mpr ⟨hy,by simp [ne,(s.open_row ax c u).2]⟩
  · simpa only [mem_insert,mem_singleton,not_or] using c.left.rare B
  · exact (card_filter_le _ _).trans (by rw [near_hits]; simp [hits])

theorem Parts.spoke_view (s : Parts G A B C O q θ r) (ax : x ∈ A)
    (c : Dye G x y r f) (high : A.card*(1-θ) ≤ ((hits G A y).card:ℝ)) :
    View G A B C r x y f := by
  have t := s.open_view ax c
  refine ⟨t.proper,t.conflict,t.row,t.first,t.second,?_⟩
  apply le_trans _ (c.right.rare C)
  apply card_le_card
  intro z hz
  obtain ⟨mem,ne⟩ := mem_filter.mp hz
  have many : Fintype.card A + r < (near G A y).card+(near G A z.val).card := by
    rw [Fintype.card_coe,near_hits,near_hits]
    have lt : (A.card:ℝ)+r < ((hits G A y).card:ℝ)+(hits G A z.val).card := by
      linarith only [high,s.flip.BA_degree z.property]
    exact_mod_cast lt
  obtain ⟨u,hu,_,ok⟩ := shared (R := fun u : A => f u.val ≠ 0) t.first many
  have z0 := t.no_other (by rw [c.first]; decide) (near_iff.mp hu).symm (not_not.mp ok)
  exact mem_filter.mpr ⟨mem,by simp [z0,ne]⟩

theorem View.shade_bill (v : View G A D H r x y f) (di : i ≠ 4) (dj : j ≠ 4)
    (ij : i ≠ j) :
    ((shade B f i).card:ℝ) * (shade C f i).card +
      (shade B f j).card * ((shade C f j).card:ℝ) ≤ vacancies G B C := by
  let h := fun u : B => (C.card:ℝ) - (near G C u.val).card
  have pair (l : Fin 5) (hl : l ≠ 4) :
      ((shade B f l).card:ℝ) * (shade C f l).card ≤ ∑ u ∈ shade B f l, h u := by
    have p := sum_le_sum (s := shade B f l) fun u hu => v.blank hl C (shade_iff.mp hu)
    simpa only [sum_const,nsmul_eq_mul] using p
  have dis : Disjoint (shade B f i) (shade B f j) :=
    disjoint_left.mpr fun _ u w => ij ((shade_iff.mp u).symm.trans (shade_iff.mp w))
  apply (add_le_add (pair i di) (pair j dj)).trans
  rw [← sum_union dis]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _)
    (fun u _ _ => sub_nonneg.mpr (near_upper G C u.val))

end Erdos917.Profile
