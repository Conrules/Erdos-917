import Erdos917.ProfileProbe

/-!
# Excluding triangles at a lower total degree threshold
-/

namespace Erdos917.Profile
open Finset
open scoped Classical

open SimpleGraph Region

variable {V : Type*} {G : SimpleGraph V}
  {A B C O U W R L P Q X Y X₀ Y₀ : Finset V} {u v x y z p a b : V}
  {r k h s n d α μ : ℕ} {q θ β δ E τ η : ℝ}
  {w : V} {F : V → V → V → Fin 5} {f : V → Fin 5}

theorem Probe.common_T (g : Probe G A B C O R q β r d) (aa : a ∈ A)
    (big : 2*(A.card:ℝ)*q < ((hits G B p).card:ℝ)+(hits G C p).card) (xa : x ∈ A) :
    r < ((hits G (B ∪ C) p ∩ hits G (B ∪ C) a) ∩ hits G (B ∪ C) x).card := by
  let T := B ∪ C
  have m : 2*(A.card:ℝ)*q < (hits G T p).card := by
    rw [parts_union g.parts,Nat.cast_add]
    exact big
  have t : (T.card:ℝ) = A.card*(1+2*q) := by
    rw [show T = B ∪ C from rfl,card_union_of_disjoint g.parts.shore_disjoint,Nat.cast_add]
    linarith only [g.parts.side,g.parts.other]
  have first := meet_size (B := T) (U := hits G T p) (W := hits G T a) hits_sub hits_sub
  have second := meet_size (B := T) (U := hits G T p ∩ hits G T a)
    (W := hits G T x) (inter_subset_left.trans hits_sub) hits_sub
  have cmp : (r:ℝ) < ((hits G T p ∩ hits G T a) ∩ hits G T x).card := by
    have i : A.card*(1+q)+r < ((hits G T a).card:ℝ) := g.parts.row_hits aa
    have j : A.card*(1+q)+r < ((hits G T x).card:ℝ) := g.parts.row_hits xa
    linarith only [m,t,first,second,i,j,Nat.cast_nonneg (α := ℝ) r]
  exact_mod_cast cmp

theorem Probe.no_pair (g : Probe G A B C O R q β r d) (pr : p ∈ R)
    (am : a ∈ hits G A p)
    (big : 2*(A.card:ℝ)*q < ((hits G B p).card:ℝ)+(hits G C p).card)
    (yb : y ∈ hits G B p) (zc : z ∈ hits G C p) : ¬G.Adj y z := by
  obtain ⟨ym,yp⟩ := hits_iff.mp yb
  obtain ⟨zm,zp⟩ := hits_iff.mp zc
  obtain ⟨aa,ap⟩ := hits_iff.mp am
  have sub : ({p,a,y,z} : Finset V) ⊆ R := by
    simp [insert_subset_iff,pr,g.keepA aa,g.in_B ym,g.swap.in_B zm]
  let T := B ∪ C
  have test := g.ready.sample (W := fun t => G.Adj t p ∧ G.Adj t a)
    sub (four_size _ _ _ _) g.small
    (inter_subset_left.trans hits_sub) (g.parts.common_A ym zm)
  obtain ⟨x,xm,t,tm,_,⟨tp,ta⟩,f,col,fixed⟩ := test (fun x m => by
    refine ⟨(hits G T p ∩ hits G T a) ∩ hits G T x,inter_subset_right,
      g.common_T aa big (hits_sub (mem_inter.mp m).1),?_⟩
    intro u hu
    obtain ⟨up,ua⟩ := mem_inter.mp (mem_inter.mp hu).1
    exact ⟨(hits_iff.mp up).2,(hits_iff.mp ua).2⟩)
  obtain ⟨xy,xz⟩ := mem_inter.mp xm
  have xa : x ∈ A := hits_sub xy
  have impossible {D H : Finset V} (c : View G A D H r x t f) : ¬G.Adj y z := by
    have hp := c.fixed_two aa ap.symm ta.symm tp.symm (fixed a (by simp)) (fixed p (by simp))
    have hy := c.fixed_one hp yp (hits_iff.mp xy).2.symm (fixed y (by simp))
    have hz := c.fixed_one hp zp (hits_iff.mp xz).2.symm (fixed z (by simp))
    exact fun yz => c.no_other (by rw [c.conflict]; decide) yz hz hy
  rcases mem_union.mp tm with tb|tc
  · exact impossible (g.parts.in_view g.crit xa tb col)
  · exact impossible (g.parts.flip.in_view g.crit xa tc col)

theorem Probe.triangle_degree (s : Probe G A B C O R q β r d) (pr : p ∈ R)
    (am : a ∈ hits G A p) (ym : y ∈ hits G B p)
    (above : (C.card:ℝ) < ((hits G C y).card:ℝ)+(hits G C p).card) :
    ((hits G B p).card:ℝ)+(hits G C p).card ≤ 2*(A.card:ℝ)*q := by
  by_contra! high
  have h := meet_size (B := C) (U := hits G C y) (W := hits G C p) hits_sub hits_sub
  have e : (0:ℝ) < (hits G C y ∩ hits G C p).card := by linarith only [h,above]
  obtain ⟨z,zm⟩ := card_pos.mp (Nat.cast_pos.mp e)
  obtain ⟨zy,zp⟩ := mem_inter.mp zm
  exact s.no_pair pr am high ym zp (hits_iff.mp zy).2.symm

end Erdos917.Profile
