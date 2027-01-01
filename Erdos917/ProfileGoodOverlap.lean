import Erdos917.ProfileGoodTriple

/-!
# An upper bound on the overlap of two large neighborhoods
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
  {ρ : ℝ}

theorem Anchors.neighbor_rows (e : Anchors G W B C r)
    (s : Probe G A B C O R q β r d) (sub : W ⊆ A)
    (pr : p ∈ R) (ur : u ∈ R) (pu : G.Adj p u)
    (ym : y ∈ hits G B p) (zm : z ∈ hits G B u) :
    ((((W ∩ hits G A p) ∩ hits G A u) ∩ hits G A y) ∩ hits G A z).card ≤ r := by
  obtain ⟨yb,yp⟩ := hits_iff.mp ym
  obtain ⟨zb,zu⟩ := hits_iff.mp zm
  by_contra! high
  have subR : ({p,y,u,z} : Finset V) ⊆ R := by
    simp [insert_subset_iff,pr,ur,s.in_B yb,s.in_B zb]
  have many : A.card*q < (B.card:ℝ) := by
    have a := mul_le_mul_of_nonneg_left s.parts.far s.parts.pos.le
    linarith only [a,s.parts.side,s.parts.margin_q,Nat.cast_nonneg (α := ℝ) r]
  obtain ⟨x,xm,b,bm,_,f,c,test⟩ := s.many_columns subR (four_size _ _ _ _)
    (inter_subset_right.trans hits_sub) high (Subset.refl B) many
  obtain ⟨s1,xz⟩ := mem_inter.mp xm
  obtain ⟨s2,xy⟩ := mem_inter.mp s1
  obtain ⟨s3,xu⟩ := mem_inter.mp s2
  obtain ⟨xw,xp⟩ := mem_inter.mp s3
  have h := (e.first xw bm c).1
  have v := s.parts.in_view s.crit (sub xw) bm c
  have ey := ((test y (by simp)).1 (hits_iff.mp xy).2.symm).resolve_right (h y yb)
  have ez := ((test z (by simp)).1 (hits_iff.mp xz).2.symm).resolve_right (h z zb)
  have ep := v.contact_color ey yp.symm (hits_iff.mp xp).2.symm (test p (by simp))
  have eu := v.contact_color ez zu.symm (hits_iff.mp xu).2.symm (test u (by simp))
  exact v.no_other (by rw [v.conflict]; decide) pu eu ep

theorem Anchors.neighbor_A (e : Anchors G W B C r)
    (s : Probe G A B C O R q β r d) (sub : W ⊆ A)
    (pr : p ∈ R) (ur : u ∈ R) (pu : G.Adj p u)
    (ym : y ∈ hits G B p) (zm : z ∈ hits G B u)
    (close : (A.card:ℝ) ≤ ((hits G A p).card:ℝ)+ρ) :
    ((hits G A u).card:ℝ)+W.card < A.card*(1+2*β)+ρ := by
  have h := Nat.cast_le (α := ℝ) |>.mpr (e.neighbor_rows s sub pr ur pu ym zm)
  linarith only [h,close,s.parts.BA_degree (hits_sub ym),s.parts.BA_degree (hits_sub zm),
    Nat.cast_nonneg (α := ℝ) r,meet_size (W := hits G A p) sub hits_sub,
    meet_size (U := W ∩ hits G A p) (W := hits G A u) (inter_subset_right.trans hits_sub) hits_sub,
    meet_size (U := (W ∩ hits G A p) ∩ hits G A u) (W := hits G A y)
      (inter_subset_right.trans hits_sub) hits_sub,
    meet_size (U := ((W ∩ hits G A p) ∩ hits G A u) ∩ hits G A y) (W := hits G A z)
      (inter_subset_right.trans hits_sub) hits_sub]

end Erdos917.Profile
