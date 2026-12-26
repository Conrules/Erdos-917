import Erdos917.OutsideRows
import Erdos917.ShoreCost

/-!
# Charging the triple common neighborhood together with external witnesses

For a shore of size y, let r vertices have a retained neighbor in
the common neighborhood of size u. There are u(y-r) missing pairs.
Outside the four main sets at least 2r-y distinct private witnesses
are needed. This second term is useful when r exceeds y/2.
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] (F : SimpleGraph V)

noncomputable def exterior (a b c : V) := absent F a \ shore F a b c

theorem shore_extended (a b c : V) :
    (holes F (shore F a b c) (shore F a b c) : ℝ) +
      holes F (shore F a b c) (shore F b a c) +
      holes F (shore F a b c) (shore F c a b) +
      holes F (shore F a b c) (common3 F a b c) +
      holes F (shore F a b c) (exterior F a b c) + 4 * (shore F a b c).card ≤
    ∑ x ∈ shore F a b c, cost F 4 x := by
  let A := shore F a b c
  let B := shore F b a c
  let C := shore F c a b
  let U := common3 F a b c
  let P := exterior F a b c
  have ab : Disjoint A B := Finset.disjoint_left.mpr fun _ hx hy =>
    ((mem_shore F).mp hx).2.1 ((mem_shore F).mp hy).2.2.1
  have ac : Disjoint (A ∪ B) C := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    simp only [A,B,C,mem_union,mem_shore] at hx hy
    tauto
  have au : Disjoint (A ∪ B ∪ C) U := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    simp only [A,B,C,U,mem_union,mem_shore,mem_common3] at hx hy
    tauto
  have ap : Disjoint (A ∪ B ∪ C ∪ U) P := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨h,no⟩ := mem_sdiff.mp hy
    have miss := (mem_absent F).mp h
    simp only [A,B,C,U,mem_union,mem_shore,mem_common3] at hx no
    tauto
  have raw : holes F A (A ∪ B ∪ C ∪ U ∪ P) ≤ holes F A univ :=
    holes_mono le_rfl (Subset.refl A) (subset_univ _)
  rw [holes_disjoint F A ap,holes_disjoint F A au,holes_disjoint F A ac,holes_disjoint F A ab]
    at raw
  have upper : (holes F A univ : ℝ) + 4*A.card = ∑ x ∈ A, cost F 4 x := by
    rw [holes,Nat.cast_sum]
    unfold cost
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_comm (A.card : ℝ)]
    rfl
  refine le_trans ?_ upper.le
  exact add_le_add_left (by exact_mod_cast raw) _

theorem common_exterior_algebra {y r u H Z : ℝ}
    (hy : 0 ≤ y) (hu : 0 ≤ u) (hz : 0 ≤ Z)
    (common : u*(y-r) ≤ H) (ext : r*(2*r-y) ≤ Z+y) :
    4*u*y - u^2 ≤ 8*(H+Z+y) := by
  rcases le_or_gt (2*r) y with small | large
  · linarith only [common,hz,hy,sq_nonneg u,mul_le_mul_of_nonneg_left small hu]
  linarith only [common,ext,mul_nonneg hy (sub_nonneg.mpr large.le),sq_nonneg (4*r-2*y-u)]

theorem common_nonadjacent (a b c : V) :
    ((common3 F a b c).card : ℝ)*((shore F a b c).card -
      ((touching F a b c).card : ℝ)) ≤ holes F (shore F a b c) (common3 F a b c) := by
  let A := shore F a b c
  let T := touching F a b c
  let U := common3 F a b c
  have eq : holes F (A \ T) U = (A \ T).card * U.card := by
    apply holes_full
    intro y hy z hz yz
    exact (mem_sdiff.mp hy).2 (mem_filter.mpr ⟨(mem_sdiff.mp hy).1,z,hz,yz⟩)
  have pay : (A \ T).card * U.card ≤ holes F A U :=
    eq.symm.le.trans (holes_mono le_rfl sdiff_subset (Subset.refl U))
  have sub : T ⊆ A := filter_subset _ _
  have diff : ((A \ T).card : ℝ) = (A.card : ℝ) - T.card := by
    rw [card_sdiff_of_subset sub,Nat.cast_sub (card_le_card sub)]
  rw [← diff,mul_comm]
  exact_mod_cast pay

variable {F} {G : SimpleGraph V} {a b c : V}

theorem AnchorTriple.common_exterior (t : AnchorTriple F a b c)
    (crit : EdgeCritical G 5) (nar : Narrow G F) (le : F ≤ G) :
    4 * ((common3 F a b c).card : ℝ)*(shore F a b c).card -
      ((common3 F a b c).card : ℝ)^2 ≤
    8 * ((holes F (shore F a b c) (common3 F a b c) : ℝ) +
      holes F (shore F a b c) (exterior F a b c) + (shore F a b c).card) := by
  let A := shore F a b c
  let T := touching F a b c
  let U := common3 F a b c
  let P := exterior F a b c
  have hy := Nat.cast_nonneg (α := ℝ) A.card
  have hz := Nat.cast_nonneg (α := ℝ) (holes F A P)
  by_cases big : 3 ≤ A.card
  · have h := t.touch_set crit nar le big
    have ext : (T.card : ℝ)*T.card ≤ (holes F A P : ℝ) + ((A \ T).card : ℝ)*T.card + T.card := by
      exact_mod_cast h.external_missing le h.ind
    have eq : ((A \ T).card : ℝ) + T.card = A.card := by
      exact_mod_cast card_sdiff_add_card_eq_card h.sub
    refine common_exterior_algebra hy (Nat.cast_nonneg U.card) hz
      (common_nonadjacent F a b c) ?_
    have cnt : (T.card : ℝ) ≤ A.card := by exact_mod_cast card_le_card h.sub
    linarith only [ext,cnt,congrArg (fun z : ℝ => z*T.card) eq]
  have small : (A.card : ℝ) ≤ 2 := by norm_cast; omega
  change 4*(U.card : ℝ)*A.card - (U.card : ℝ)^2 ≤
    8*((holes F A U : ℝ)+holes F A P+A.card)
  linarith only [hz,Nat.cast_nonneg (α := ℝ) (holes F A U),
    sq_nonneg ((U.card : ℝ)-2*A.card),mul_le_mul_of_nonneg_left small hy]

end Erdos917
