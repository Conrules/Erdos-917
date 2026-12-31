import Erdos917.ProfileAnchors
import Erdos917.ProfileDensePaths

/-!
# Fixed contact tests using the two accepted subsets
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

theorem Anchors.contact_cap (e : Anchors G A X Y r) (s : Probe G A B C O R q β r d)
    (xb : X ⊆ B) (yc : Y ⊆ C) (pr : p ∈ R) (am : a ∈ hits G A p) (zm : z ∈ hits G Y p) :
    ((hits G X p).card:ℝ) ≤ A.card*q := by
  by_contra! high
  obtain ⟨aa,ap⟩ := hits_iff.mp am
  obtain ⟨zy,zp⟩ := hits_iff.mp zm
  have zc := yc zy
  have sub : ({p,a,z,z} : Finset V) ⊆ R := by
    simp [insert_subset_iff,pr,s.keepA aa,s.swap.in_B zc]
  have many := s.parts.hit_many aa (hits_sub.trans xb) high
  obtain ⟨u,um,x,xm,f,c,test⟩ := s.test_B.sample_col sub (four_size _ _ _ _) s.small
    (inter_subset_right.trans hits_sub) many (fun u => hits G A u ∩ hits G A z)
    (fun u hu => ⟨inter_subset_left,s.parts.common_A (hits_sub (mem_inter.mp hu).2) zc⟩)
  obtain ⟨up,ua⟩ := mem_inter.mp um
  obtain ⟨xu,xz⟩ := mem_inter.mp xm
  have ax := hits_sub xu
  have v := s.parts.in_view s.crit ax (hits_sub ua) c
  have hp := v.fixed_two aa ap.symm (hits_iff.mp ua).2.symm (hits_iff.mp up).2.symm
    (test a (by simp)) (test p (by simp))
  have hz := v.fixed_one hp zp (hits_iff.mp xz).2.symm (test z (by simp))
  exact (e.first ax (hits_sub up) c).2 z zy hz

theorem Anchors.joint_rows (e : Anchors G A X Y r) (s : Probe G A B C O R q β r d)
    (xb : X ⊆ B) (yc : Y ⊆ C) (pr : p ∈ R)
    (ym : y ∈ hits G X p) (zm : z ∈ hits G Y p) (many : A.card*q < ((hits G X z).card:ℝ)) :
    ((hits G A p ∩ hits G A y) ∩ hits G A z).card ≤ r := by
  obtain ⟨yx,yp⟩ := hits_iff.mp ym
  obtain ⟨zy,zp⟩ := hits_iff.mp zm
  by_contra! high
  have sub : ({p,y,z,z} : Finset V) ⊆ R := by
    simp [insert_subset_iff,pr,s.in_B (xb yx),s.swap.in_B (yc zy)]
  obtain ⟨x,xm,u,um,_,f,c,test⟩ := s.many_columns sub (four_size _ _ _ _)
    (inter_subset_right.trans hits_sub) high (hits_sub.trans xb) many
  obtain ⟨xh,xz⟩ := mem_inter.mp xm
  obtain ⟨xp,xy⟩ := mem_inter.mp xh
  have h := e.first (hits_sub xp) (hits_sub um) c
  have v := s.parts.in_view s.crit (hits_sub xp) (xb (hits_sub um)) c
  have ey := ((test y (by simp)).1 (hits_iff.mp xy).2.symm).resolve_right (h.1 y yx)
  have ep := v.contact_color ey yp.symm (hits_iff.mp xp).2.symm (test p (by simp))
  exact h.2 z zy (v.fixed_one ep zp (hits_iff.mp xz).2.symm (test z (by simp)))

theorem Anchors.first_cap (e : Anchors G A X Y r) (s : Probe G A B C O R q β r d)
    (xb : X ⊆ B) (yc : Y ⊆ C) (pr : p ∈ R)
    (ym : y ∈ hits G X p) (zm : z ∈ hits G Y p) (many : A.card*q < ((hits G X z).card:ℝ)) :
    ((hits G A p).card:ℝ)+(hits G A y).card+(hits G A z).card ≤ 2*(A.card:ℝ)+r := by
  have low : (((hits G A p ∩ hits G A y) ∩ hits G A z).card:ℝ) ≤ r :=
    Nat.cast_le.mpr (e.joint_rows s xb yc pr ym zm many)
  have h := meet_size (U := hits G A p) (W := hits G A y) hits_sub hits_sub
  have g := meet_size (U := hits G A p ∩ hits G A y) (W := hits G A z)
    (inter_subset_left.trans hits_sub) hits_sub
  linarith only [h,g,low]

end Erdos917.Profile
