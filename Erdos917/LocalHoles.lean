import Erdos917.SplitSide

/-!
# The additional missing pairs that pay for the local weights

The single-anchor class seeing a lies outside the nonneighborhood
of a. Its missing pairs are disjoint from the private-witness count.
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] (F : SimpleGraph V)

theorem shore_extra_single (a b c : V) :
    (holes F (shore F a b c) (shore F a b c) : ℝ) +
      holes F (shore F a b c) (shore F b a c) +
      holes F (shore F a b c) (shore F c a b) +
      holes F (shore F a b c) (common3 F a b c) +
      holes F (shore F a b c) (exterior F a b c) +
      holes F (shore F a b c) (singleView F a b c) + 4 * (shore F a b c).card ≤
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
  have sep : Disjoint (A ∪ B ∪ C ∪ U ∪ P) (singleView F a b c) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    simp only [A,B,C,U,P,exterior,mem_sdiff,mem_absent,mem_union,mem_shore,mem_common3,
      mem_singleView] at hx hy
    tauto
  have raw : holes F A (A ∪ B ∪ C ∪ U ∪ P ∪ singleView F a b c) ≤ holes F A univ :=
    holes_mono le_rfl (Subset.refl A) (subset_univ _)
  rw [holes_disjoint F A sep,holes_disjoint F A ap,holes_disjoint F A au,holes_disjoint F A ac,holes_disjoint F A ab]
    at raw
  have upper : (holes F A univ : ℝ) + 4*A.card = ∑ x ∈ A, cost F 4 x := by
    rw [holes,Nat.cast_sum]
    unfold cost
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_comm (A.card : ℝ)]
    rfl
  refine le_trans ?_ upper.le
  exact add_le_add_left (by exact_mod_cast raw) _

namespace Accounts

variable {F} {G : SimpleGraph V} {a b c : V} {m i q : ℕ}

theorem local_holes (s : ShoreData G F a (shore F a b c) m i q) (le : F ≤ G) :
    let p := side F a b c m i q
    let l := losses G F a b c m q
    (holes F (shore F a b c) (singleView F a b c) : ℝ) ≤
      p.D+l.J-p.demand (common3 F a b c).card (between F a b c) (between F c a b)-l.f := by
  let A := shore F a b c
  have out : ((A.card - q : ℕ) : ℝ) * (↑(A.card - q : ℕ) : ℝ) ≤
      holes F A (exterior F a b c) + (m : ℝ) * ↑(A.card - q : ℕ) + 2 * A.card := by
    exact_mod_cast s.outside
  have size : q + m ≤ A.card := s.size
  rw [Nat.cast_sub (show q ≤ A.card by omega)] at out
  have slack := arcs_slack F (shore F a b c)
  rw [internalArcs] at slack
  simp only [Side.demand,side,losses,between]
  rw [holes_reverse F (shore F c a b),shore_swap F a c b,extraCost_eq]
  unfold A at out
  linarith only [out,touch_deficit G F le a b c q,slack,shore_extra_single F a b c]

end Accounts
end Erdos917
