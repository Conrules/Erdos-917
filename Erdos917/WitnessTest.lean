import Erdos917.WitnessChoice
import Erdos917.CenterLimit

/-!
# A quadratic test for witnesses seeing a prescribed anchor
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {a b c x y : V}
    {A T X D P : Finset V} {p : V → V} {α β d k t h L H r : ℝ}

open Accounts

structure PrivateTest (n P a b d u v z y M B K L H h : ℝ) : Prop where
  count : 0 ≤ h
  cap : h ≤ v
  holes : h*(y-1) ≤ K
  charge : h*(P+0.2*n+y-a-u)+h^2/3 ≤ L+H
  third : let r := 2*n-2*b-a-u-d
          ∀ k t : ℝ, 0 ≤ k → 0 ≤ t →
          2*t*h*(z+k*r) ≤ t^2*((z-k*r)^2+4*k*M)+h^2+
            4*t*(B+H+h*(u-y)-h^2/3+k*(L+H))

variable {u R : ℝ} {Y : Finset V}

theorem PrivateBatch.test (s : PrivateBatch G F a A T X p)
    (crit : EdgeCritical G 5) (pair : Coupled G F) (le : F ≤ G)
    (cap : CenterLimit G F R) (sz : (T.card:ℝ) = u ∨ X = ∅)
    (targets : ∀ x ∈ A, F.Adj b x) (images : ∀ x ∈ Y, F.Adj b x)
    (seen : ∀ z ∈ D, F.Adj b z) (floor : ∀ z ∈ D, d ≤ cost F 4 z)
    (low : ∀ x ∈ A, α ≤ cost F 4 x) (other : ∀ x ∈ Y, β ≤ cost F 4 x)
    (sep : Disjoint D A) (away : Disjoint D Y)
    (left : extraCost F X α ≤ L) (right : extraCost F Y β ≤ H) (im : X.image p ⊆ Y) :
    PrivateTest (Fintype.card V+2) R α (cost F 4 b) d β Y.card D.card u
      (extraCost F D d) (holes F A D) (holes F A Y) L H X.card := by
  have sub := s.sub.trans s.targets.sub
  have dest (x) (hx : x ∈ X) : p x ∈ Y := im (mem_image_of_mem _ hx)
  have see (x) (hx : x ∈ X) : F.Adj b (p x) := images _ (dest x hx)
  have budget : extraCost F (X.image p) β ≤ H :=
    (sum_le_sum_of_subset_of_nonneg im (fun x hx _ => sub_nonneg.mpr (other x hx))).trans right
  have size : (X.card:ℝ)*T.card = X.card*u := by
    rcases sz with he | he
    · rw [he]
    simp [he]
  refine ⟨Nat.cast_nonneg _,Nat.cast_le.mpr ?_,?_,?_,?_⟩
  · exact (card_image_iff.mpr s.inj).symm.le.trans (card_le_card im)
  · have hm : (holes F (X.image p) T:ℝ) ≤ holes F A Y := by
      rw [holes_reverse F A Y]
      exact Nat.cast_le.mpr (holes_mono le_rfl im s.targets.sub)
    linarith only [hm,s.missing_targets le,size]
  · have bill := s.image_charge crit pair le see (u:=R) (f:=0.2)
      (by rw [show (1-0.2:ℝ) = 0.8 by norm_num]; exact cap) (by norm_num) left budget
    linarith only [bill,size]
  intro r' k t hk ht
  have bnd := s.third_class crit pair le (fun x hx => targets x (sub hx)) see
    seen floor (r:=r') le_rfl (fun x hx => low x (sub hx)) (fun x hx => other _ (dest x hx))
    sep (away.mono_right im) left budget hk ht
  linarith only [bnd,congrArg (fun z : ℝ => t*z) size]

end Erdos917
