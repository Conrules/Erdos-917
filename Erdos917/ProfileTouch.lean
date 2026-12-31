import Erdos917.ProfileProbe

/-!
# Testing overlapping neighborhoods of fixed adjacent vertices
-/

namespace Erdos917.Profile
open Finset
open scoped Classical

open SimpleGraph Region

variable {V : Type*} {G : SimpleGraph V}
  {A B C O U W R L P Q X Y X₀ Y₀ : Finset V} {u v x y z p a b : V}
  {r k h s n d α μ : ℕ} {q θ β δ E τ η : ℝ}
  {w : V} {F : V → V → V → Fin 5} {f : V → Fin 5}

theorem Probe.many_columns (s : Probe G A B C O R q β r d) (sub : L ⊆ R) (size : L.card ≤ 4)
    (ax : U ⊆ A) (big : r < U.card) (by' : W ⊆ B) (mass : A.card*q < (W.card:ℝ)) :
    ∃ x ∈ U, ∃ y ∈ W, G.Adj x y ∧ Pass G r L x y := by
  obtain ⟨x,xm,y,_,xy,ym,pass⟩ := s.test_B.sample (W := fun v => v ∈ W)
    sub size s.small ax big (fun x hx =>
      ⟨W ∩ hits G B x,inter_subset_right,s.parts.hit_many (ax hx) by' mass,
        fun _ h => (mem_inter.mp h).1⟩)
  exact ⟨x,xm,y,ym,xy,pass⟩

theorem Probe.adjacent (s : Probe G A B C O R q β r d) (pr : p ∈ R)
    (ym : y ∈ hits G B p) (many : r < (hits G A p).card) :
    ((hits G C y ∩ hits G C p).card:ℝ) ≤ A.card*q := by
  obtain ⟨yb,yp⟩ := hits_iff.mp ym
  by_contra! high
  have sub : ({p,y,p,y} : Finset V) ⊆ R := by
    simp [insert_subset_iff,pr,s.in_B yb]
  obtain ⟨x,xm,z,zm,_,f,col,test⟩ := s.swap.many_columns sub (four_size _ _ _ _)
    hits_sub many (inter_subset_left.trans hits_sub) high
  obtain ⟨zy,zp⟩ := mem_inter.mp zm
  have c := s.parts.flip.in_view s.crit (hits_sub xm) (hits_sub zy) col
  have ey := c.center_color s.parts.flip (hits_sub zy) yb (hits_iff.mp zy).2.symm
    (test y (by simp))
  have tp := test p (by simp)
  have ep := c.fixed_one ey yp.symm (hits_iff.mp xm).2.symm tp
  have other := tp.2 (hits_iff.mp zp).2.symm
  rw [ep] at other
  exact absurd other (by decide)

theorem Probe.pair_columns (s : Probe G A B C O R q β r d) (pr : p ∈ R)
    (ym : y ∈ hits G B p) (zm : z ∈ hits G C p) (ub : u ∈ B) (uz : G.Adj u z)
    (many : r < (hits G A p ∩ hits G A z).card) :
    ((hits G C y ∩ hits G C u).card:ℝ) ≤ A.card*q := by
  obtain ⟨yb,yp⟩ := hits_iff.mp ym
  obtain ⟨zc,zp⟩ := hits_iff.mp zm
  by_contra! high
  have sub : ({p,y,z,u} : Finset V) ⊆ R := by
    simp [insert_subset_iff,pr,s.in_B yb,s.swap.in_B zc,s.in_B ub]
  obtain ⟨x,xm,b,bm,_,f,col,test⟩ := s.swap.many_columns sub (four_size _ _ _ _)
    (inter_subset_left.trans hits_sub) many (inter_subset_left.trans hits_sub) high
  obtain ⟨by',bu⟩ := mem_inter.mp bm
  obtain ⟨xp,xz⟩ := mem_inter.mp xm
  have c := s.parts.flip.in_view s.crit (hits_sub xp) (hits_sub by') col
  have ey := c.center_color s.parts.flip (hits_sub by') yb (hits_iff.mp by').2.symm
    (test y (by simp))
  have eu := c.center_color s.parts.flip (hits_sub by') ub (hits_iff.mp bu).2.symm
    (test u (by simp))
  have ep := c.fixed_one ey yp.symm (hits_iff.mp xp).2.symm (test p (by simp))
  have ez := c.fixed_one eu uz.symm (hits_iff.mp xz).2.symm (test z (by simp))
  exact c.no_other (by rw [c.conflict]; decide) zp ep ez

theorem Probe.triangle (s : Probe G A B C O R q β r d) (pr : p ∈ R)
    (ym : y ∈ hits G B p) (zm : z ∈ hits G C p) (yz : G.Adj y z) :
    (hits G A p ∩ hits G A z).card ≤ r := by
  by_contra! many
  have e := s.pair_columns pr ym zm (hits_sub ym) yz many
  rw [inter_self] at e
  linarith only [e,s.parts.BC_degree (hits_sub ym),Nat.cast_nonneg (α := ℝ) r]

theorem Probe.triangle_sum (s : Probe G A B C O R q β r d) (pr : p ∈ R)
    (ym : y ∈ hits G B p)
    (above : (C.card:ℝ) < ((hits G C y).card:ℝ)+(hits G C p).card) :
    ((hits G A p).card:ℝ)+(hits G C p).card ≤ (C.card:ℝ)+r := by
  rcases lt_or_ge r (hits G A p).card with many|few
  · have inter := meet_size (B := C) (U := hits G C y) (W := hits G C p) hits_sub hits_sub
    have pos : (0:ℝ) < (hits G C y ∩ hits G C p).card := by linarith only [above,inter]
    obtain ⟨z,hz⟩ := card_pos.mp (Nat.cast_pos.mp pos)
    obtain ⟨zy,zp⟩ := mem_inter.mp hz
    have a : ((hits G A p ∩ hits G A y).card:ℝ) ≤ r :=
      Nat.cast_le.mpr (s.swap.triangle pr zp ym (hits_iff.mp zy).2)
    have b := meet_size (B := A) (U := hits G A p) (W := hits G A y) hits_sub hits_sub
    linarith only [inter,s.adjacent pr ym many,b,a,s.parts.deg_B (hits_sub ym),
      Nat.cast_nonneg (α := ℝ) r]
  · linarith only [hits_le G C p,show ((hits G A p).card:ℝ) ≤ r from Nat.cast_le.mpr few]

end Erdos917.Profile
