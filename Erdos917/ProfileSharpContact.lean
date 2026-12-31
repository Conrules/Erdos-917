import Erdos917.ProfileAnchorCaps

/-!
# Charging a double contact to the missing degree at either endpoint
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

theorem Anchors.pair_rows (e : Anchors G A X Y r) (s : Probe G A B C O R q β r d)
    (xb : X ⊆ B) (pr : p ∈ R) (ym : y ∈ hits G X p)
    (zm : z ∈ hits G C p) (many : A.card*q < ((hits G X z).card:ℝ)) :
    (hits G A p ∩ hits G A y).card ≤ r := by
  obtain ⟨yx,yp⟩ := hits_iff.mp ym
  obtain ⟨zc,zp⟩ := hits_iff.mp zm
  by_contra! high
  have sub : ({p,y,z,z} : Finset V) ⊆ R := by
    simp [insert_subset_iff,pr,s.in_B (xb yx),s.swap.in_B zc]
  obtain ⟨x,xm,u,um,_,f,c,test⟩ := s.many_columns sub (four_size _ _ _ _)
    (inter_subset_left.trans hits_sub) high (hits_sub.trans xb) many
  obtain ⟨xp,xy⟩ := mem_inter.mp xm
  have ax := hits_sub xp
  have ub := xb (hits_sub um)
  have h := e.first ax (hits_sub um) c
  have v := s.parts.in_view s.crit ax ub c
  have ey := ((test y (by simp)).1 (hits_iff.mp xy).2.symm).resolve_right (h.1 y yx)
  have ep := v.contact_color ey yp.symm (hits_iff.mp xp).2.symm (test p (by simp))
  have ez := v.center_color s.parts ub zc (hits_iff.mp um).2.symm (test z (by simp))
  exact v.no_other (by rw [v.conflict]; decide) zp ep ez

theorem Anchors.single_cap (e : Anchors G A X Y r) (s : Probe G A B C O R q β r d)
    (xb : X ⊆ B) (pr : p ∈ R) (ym : y ∈ hits G X p)
    (zm : z ∈ hits G C p) (many : A.card*q < ((hits G X z).card:ℝ)) :
    ((hits G A p).card:ℝ)+(hits G A y).card ≤ (A.card:ℝ)+r := by
  have low : ((hits G A p ∩ hits G A y).card:ℝ) ≤ r :=
    Nat.cast_le.mpr (e.pair_rows s xb pr ym zm many)
  linarith only [low,meet_size (U := hits G A p) (W := hits G A y) hits_sub hits_sub]

theorem Pools.both_caps (h : Pools G A B C q β P Q)
    (s : Probe G A B C O R q β r d) (pr : p ∈ R)
    (ym : y ∈ hits G (B \ P) p) (zm : z ∈ hits G (C \ Q) p) :
    ((hits G A p).card:ℝ)+(hits G A y).card ≤ (A.card:ℝ)+r ∧
    ((hits G A p).card:ℝ)+(hits G A z).card ≤ (A.card:ℝ)+r := by
  have e := h.anchors s.parts s.crit
  exact ⟨e.single_cap s sdiff_subset pr ym (hits_mono sdiff_subset zm) (h.C_hits (hits_sub zm)),
    e.swap.single_cap s.swap sdiff_subset pr zm (hits_mono sdiff_subset ym)
      (h.B_hits s.parts (hits_sub ym))⟩

end Erdos917.Profile
