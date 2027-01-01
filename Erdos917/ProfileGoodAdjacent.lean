import Erdos917.ProfileGoodTriple

/-!
# Testing an edge incident to a point with many neighbors in the largest part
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

theorem Anchors.neighbor_inter (e : Anchors G W B C r)
    (s : Probe G A B C O R q β r d) (sub : W ⊆ A)
    (pr : p ∈ R) (ur : u ∈ R) (pu : G.Adj p u)
    (ym : y ∈ hits G B p) (am : a ∈ hits G A u)
    (close : (A.card:ℝ) ≤ ((hits G A p).card:ℝ)+ρ)
    (ample : 2*A.card*β+ρ ≤ (W.card:ℝ)) :
    (hits G B u ∩ hits G B a).card ≤ r := by
  obtain ⟨yb,yp⟩ := hits_iff.mp ym
  obtain ⟨aa,au⟩ := hits_iff.mp am
  by_contra! high
  have subR : ({u,a,p,y} : Finset V) ⊆ R := by
    simp [insert_subset_iff,pr,ur,s.in_B yb,s.keepA aa]
  let T := (W ∩ hits G A p) ∩ hits G A y
  have inA : T ⊆ A := inter_subset_right.trans hits_sub
  have large (b : V) (m : b ∈ hits G B u ∩ hits G B a) :
      T ∩ hits G A b ⊆ hits G A b ∧ r < (T ∩ hits G A b).card := by
    refine ⟨inter_subset_right,?_⟩
    have l : (W.card:ℝ) + ((hits G A p).card:ℝ) + (hits G A y).card ≤
        2*A.card + (T.card:ℝ) := by
      dsimp only [T]
      linarith only [meet_size (W := hits G A p) sub hits_sub,
        meet_size (U := W ∩ hits G A p) (W := hits G A y) (inter_subset_left.trans sub) hits_sub]
    have h : (r:ℝ) < (T ∩ hits G A b).card := by
      linarith only [meet_size (W := hits G A b) inA hits_sub,close,ample,l,
        s.parts.BA_degree yb,s.parts.BA_degree (hits_sub (mem_inter.mp m).1),
        Nat.cast_nonneg (α := ℝ) r]
    exact_mod_cast h
  obtain ⟨b,bm,x,xm,f,col,test⟩ := s.test_B.sample_col subR (four_size _ _ _ _)
    s.small (inter_subset_left.trans hits_sub) high (fun b => T ∩ hits G A b) large
  obtain ⟨bu,ba⟩ := mem_inter.mp bm
  obtain ⟨xp',xy⟩ := mem_inter.mp (mem_inter.mp xm).1
  obtain ⟨xw,xp⟩ := mem_inter.mp xp'
  have v := s.parts.in_view s.crit (sub xw) (hits_sub bu) col
  have ey := ((test y (by simp)).1 (hits_iff.mp xy).2.symm).resolve_right
    ((e.first xw (hits_sub bu) col).1 y yb)
  have ep := v.contact_color ey yp.symm (hits_iff.mp xp).2.symm (test p (by simp))
  have eu := v.fixed_two aa au.symm (hits_iff.mp ba).2.symm (hits_iff.mp bu).2.symm
    (test a (by simp)) (test u (by simp))
  exact v.no_other (by rw [v.conflict]; decide) pu eu ep

theorem Anchors.neighbor_B (e : Anchors G W B C r)
    (s : Probe G A B C O R q β r d) (sub : W ⊆ A)
    (pr : p ∈ R) (ur : u ∈ R) (pu : G.Adj p u)
    (ym : y ∈ hits G B p) (am : a ∈ hits G A u)
    (close : (A.card:ℝ) ≤ ((hits G A p).card:ℝ)+ρ)
    (ample : 2*A.card*β+ρ ≤ (W.card:ℝ)) :
    ((hits G B u).card:ℝ) ≤ A.card*q := by
  by_contra! high
  exact not_lt_of_ge (e.neighbor_inter s sub pr ur pu ym am close ample)
    (s.parts.hit_many (hits_sub am) hits_sub high)

end Erdos917.Profile
