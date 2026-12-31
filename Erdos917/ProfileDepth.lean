import Erdos917.ProfileGuard

/-!
# Testing two fixed contacts of an external point
-/

namespace Erdos917.Profile
open Finset
open scoped Classical

open SimpleGraph Region

variable {V : Type*} {G : SimpleGraph V}
  {A B C O U W R L P Q X Y X₀ Y₀ : Finset V} {u v x y z p a b : V}
  {r k h s n d : ℕ} {q θ β δ E : ℝ}
  {w : V} {F : V → V → V → Fin 5} {f : V → Fin 5}

theorem meet_size (s : U ⊆ B) (t : W ⊆ B) :
    (U.card:ℝ)+W.card ≤ B.card + ((U ∩ W).card:ℝ) := by
  exact_mod_cast intersect_count s t

theorem parts_union (p : Parts G A B C O q β r) (x : V) :
    (hits G (B ∪ C) x).card = (hits G B x).card+(hits G C x).card := by
  have e : hits G (B ∪ C) x = hits G B x ∪ hits G C x := filter_union _ _ _
  rw [e,card_union_of_disjoint (p.shore_disjoint.mono hits_sub hits_sub)]

theorem Parts.common_A (s : Parts G A B C O q β r) (yb : y ∈ B) (zc : z ∈ C) :
    r < (hits G A y ∩ hits G A z).card := by
  have l : A.card*(1-β)+r < ((hits G A y).card:ℝ) := by
    rw [← near_hits]
    exact s.base_degree ⟨y,yb⟩
  have m : A.card*(1-(1-β))+r < ((hits G A z).card:ℝ) := by
    rw [← near_hits]
    exact s.flip.base_degree ⟨z,zc⟩
  have t : (r:ℝ) < (hits G A y ∩ hits G A z).card := by
    linarith only [l,m,Nat.cast_nonneg (α := ℝ) r,
      meet_size (U := hits G A y) (W := hits G A z) hits_sub hits_sub]
  exact_mod_cast t

theorem Parts.row_hits (s : Parts G A B C O q β r) (xa : x ∈ A) :
    A.card*(1+q)+r < ((hits G (B ∪ C) x).card:ℝ) := by
  rw [parts_union s,Nat.cast_add,← near_hits,← near_hits]
  exact s.rows ⟨x,xa⟩

theorem Guard.common_T (g : Guard G A B C O R q β r d p a) (xa : x ∈ A) :
    r < ((hits G (B ∪ C) p ∩ hits G (B ∪ C) a) ∩ hits G (B ∪ C) x).card := by
  let T := B ∪ C
  have l : 2*(A.card:ℝ)*q ≤ B.card :=
    by linarith only [g.parts.side,mul_le_mul_of_nonneg_left g.parts.far g.parts.pos.le]
  have m : (B.card:ℝ) < (hits G T p).card := by
    rw [parts_union g.parts]
    exact_mod_cast g.above
  have t : (T.card:ℝ) = A.card*(1+2*q) := by
    rw [show T = B ∪ C from rfl,card_union_of_disjoint g.parts.shore_disjoint,Nat.cast_add]
    linarith only [g.parts.side,g.parts.other]
  have first := meet_size (B := T) (U := hits G T p) (W := hits G T a) hits_sub hits_sub
  have second := meet_size (B := T) (U := hits G T p ∩ hits G T a)
    (W := hits G T x) (inter_subset_left.trans hits_sub) hits_sub
  have cmp : (r:ℝ) < ((hits G T p ∩ hits G T a) ∩ hits G T x).card := by
    have i : A.card*(1+q)+r < ((hits G T a).card:ℝ) := g.parts.row_hits g.row
    have j : A.card*(1+q)+r < ((hits G T x).card:ℝ) := g.parts.row_hits xa
    linarith only [l,m,t,first,second,i,j,Nat.cast_nonneg (α := ℝ) r]
  exact_mod_cast cmp

theorem Parts.in_view (s : Parts G A B C O q β r) (crit : EdgeCritical G 5)
    (xa : x ∈ A) (yb : y ∈ B) (col : Dye G x y r f) : View G A B C r x y f :=
  s.view (a := ⟨x,xa⟩) (b := ⟨y,yb⟩) crit col.proper col.first col.left col.right

theorem View.fixed_two (c : View G A B C r x y f) (aa : a ∈ A) (pa : G.Adj p a)
    (ay : G.Adj a y) (py : G.Adj p y)
    (ta : Follows G x y f a) (tp : Follows G x y f p) : f p = 2 := by
  have h := (ta.2 ay).resolve_right (c.row a aa).2
  exact (tp.2 py).resolve_left (c.no_other (by rw [c.conflict]; decide) pa h)

theorem View.fixed_one (c : View G A B C r x y f) (hp : f p = 2)
    (zp : G.Adj z p) (zx : G.Adj z x) (tz : Follows G x y f z) : f z = 1 :=
  (tz.1 zx).resolve_right (c.no_other (by rw [c.conflict]; decide) zp hp)

theorem Guard.no_pair (g : Guard G A B C O R q β r d p a)
    (yb : y ∈ hits G B p) (zc : z ∈ hits G C p) : ¬G.Adj y z := by
  obtain ⟨ym,yp⟩ := hits_iff.mp yb
  obtain ⟨zm,zp⟩ := hits_iff.mp zc
  let T := B ∪ C
  have test := g.ready.sample (W := fun t => G.Adj t p ∧ G.Adj t a)
    (g.kept_four ym zm) (four_size _ _ _ _) g.small
    (inter_subset_left.trans hits_sub) (g.parts.common_A ym zm)
  obtain ⟨x,xm,t,tm,_,⟨tp,ta⟩,f,col,fixed⟩ := test (fun x m => by
    refine ⟨(hits G T p ∩ hits G T a) ∩ hits G T x,inter_subset_right,
      g.common_T (hits_sub (mem_inter.mp m).1),?_⟩
    intro u hu
    obtain ⟨up,ua⟩ := mem_inter.mp (mem_inter.mp hu).1
    exact ⟨(hits_iff.mp up).2,(hits_iff.mp ua).2⟩)
  obtain ⟨xy,xz⟩ := mem_inter.mp xm
  have xa : x ∈ A := hits_sub xy
  have impossible {D H : Finset V} (c : View G A D H r x t f) : ¬G.Adj y z := by
    have hp := c.fixed_two g.row g.edge ta.symm tp.symm (fixed a (by simp)) (fixed p (by simp))
    have hy := c.fixed_one hp yp (hits_iff.mp xy).2.symm (fixed y (by simp))
    have hz := c.fixed_one hp zp (hits_iff.mp xz).2.symm (fixed z (by simp))
    exact fun yz => c.no_other (by rw [c.conflict]; decide) yz hz hy
  rcases mem_union.mp tm with tb|tc
  · exact impossible (g.parts.in_view g.crit xa tb col)
  · exact impossible (g.parts.flip.in_view g.crit xa tc col)

end Erdos917.Profile
