import Erdos917.ProfileGoodPayment

/-!
# Testing an outside point on a set of rows with both color restrictions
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

theorem Anchors.good_inter (e : Anchors G W B C r)
    (s : Probe G A B C O R q β r d) (sub : W ⊆ A)
    (pr : p ∈ R) (ym : y ∈ hits G B p) (zm : z ∈ hits G C p) :
    ((W ∩ hits G A p) ∩ hits G A y).card ≤ r := by
  obtain ⟨yb,yp⟩ := hits_iff.mp ym
  obtain ⟨zc,zp⟩ := hits_iff.mp zm
  by_contra! high
  have subR : ({p,y,z,z} : Finset V) ⊆ R := by
    simp [insert_subset_iff,pr,s.in_B yb,s.swap.in_B zc]
  have many : A.card*q < ((hits G B z).card:ℝ) := by
    linarith only [s.parts.flip.BC_degree zc,Nat.cast_nonneg (α := ℝ) r]
  obtain ⟨x,xm,u,um,_,f,c,test⟩ := s.many_columns subR (four_size _ _ _ _)
    (inter_subset_right.trans hits_sub) high hits_sub many
  obtain ⟨xx,xy⟩ := mem_inter.mp xm
  obtain ⟨xw,xp⟩ := mem_inter.mp xx
  have v := s.parts.in_view s.crit (sub xw) (hits_sub um) c
  have ey := ((test y (by simp)).1 (hits_iff.mp xy).2.symm).resolve_right
    ((e.first xw (hits_sub um) c).1 y yb)
  have ep := v.contact_color ey yp.symm (hits_iff.mp xp).2.symm (test p (by simp))
  have ez := v.center_color s.parts (hits_sub um) zc (hits_iff.mp um).2.symm (test z (by simp))
  exact v.no_other (by rw [v.conflict]; decide) zp ep ez

theorem Anchors.good_triple (e : Anchors G W B C r)
    (s : Probe G A B C O R q β r d) (sub : W ⊆ A)
    (pr : p ∈ R) (ym : y ∈ hits G B p) (zm : z ∈ hits G C p) :
    ((hits G A p).card:ℝ)+W.card < A.card*(1+β) := by
  have h := Nat.cast_le (α := ℝ) |>.mpr (e.good_inter s sub pr ym zm)
  linarith only [h,meet_size (W := hits G A p) sub hits_sub,
    meet_size (U := W ∩ hits G A p) (W := hits G A y) (inter_subset_left.trans sub) hits_sub,
    s.parts.BA_degree (hits_sub ym)]

theorem Anchors.close_avoids (e : Anchors G W B C r)
    (s : Probe G A B C O R q β r d) (sub : W ⊆ A)
    (pr : p ∈ R) (ym : y ∈ hits G B p)
    (close : (A.card:ℝ) ≤ ((hits G A p).card:ℝ)+ρ)
    (ample : A.card*β+ρ ≤ (W.card:ℝ)) : hits G C p = ∅ := by
  apply eq_empty_of_forall_notMem
  intro z zm
  linarith only [e.good_triple s sub pr ym zm,close,ample]

end Erdos917.Profile
