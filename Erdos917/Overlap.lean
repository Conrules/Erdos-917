import Erdos917.Shore
import Erdos917.Slack

/-!
# Counting the overlap term in the edge error

An oriented edge xy and a common nonneighbor z can be counted
by z first. The edge then belongs to the graph on the nonneighbors
of z. We need both the unweighted count and a reciprocal weighting.
-/

namespace Erdos917
open Finset SimpleGraph
open scoped Classical

variable {V : Type*} [Fintype V] (F : SimpleGraph V)

/-- Oriented edges among nonneighbors of a vertex. -/
noncomputable def insideArcs (z : V) : ℕ :=
  ((arcs F).filter fun e => z ∈ absent F e.1 ∩ absent F e.2).card

theorem insideArcs_le (z : V) : insideArcs F z ≤ lack F z ^ 2 := by
  have sub : ((arcs F).filter fun e => z ∈ absent F e.1 ∩ absent F e.2) ⊆
      absent F z ×ˢ absent F z := by
    intro e he
    obtain ⟨h,k⟩ := mem_inter.mp (mem_filter.mp he).2
    exact mem_product.mpr ⟨(mem_absent F).mpr fun a => (mem_absent F).mp h a.symm,
      (mem_absent F).mpr fun b => (mem_absent F).mp k b.symm⟩
  have b := card_le_card sub
  rw [card_product,← sq] at b
  exact b

theorem overlap_double (w : V → ℝ) :
    (∑ x, ∑ y ∈ outNbr F x, ∑ z ∈ absent F x ∩ absent F y, w z) =
      ∑ z, (insideArcs F z : ℝ) * w z := by
  let f (e : V × V) := absent F e.1 ∩ absent F e.2
  have first : (∑ x, ∑ y ∈ outNbr F x, ∑ z ∈ absent F x ∩ absent F y, w z) =
      ∑ e ∈ arcs F, ∑ z ∈ f e, w z := by
    simp only [arcs,outNbr,f,sum_filter,Fintype.sum_prod_type]
  rw [first]
  have rewrite_sum (e : V × V) :
      ∑ z ∈ f e, w z = ∑ z, if z ∈ f e then w z else 0 := by simp
  simp_rw [rewrite_sum]
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  rfl

theorem rowLoss_total :
    (∑ x, (rowLoss F x : ℝ)) = ∑ z, (insideArcs F z : ℝ) := by
  simpa only [sum_const,nsmul_eq_mul,mul_one,rowLoss,overlap,Nat.cast_sum] using
    overlap_double F (fun _ => 1)

variable {F} {k : ℝ}

/-- The part of an edge's error arising from common nonneighbors. -/
theorem ReciprocalLinks.edge_overlap (h : ReciprocalLinks F k) {x y : V}
    (e : F.Adj x y) :
    mass F k - 1 + (∑ z ∈ absent F x ∩ absent F y, recipWeight F k z) ≤
      nonMass F k x + nonMass F k y := by
  have p : mass F k + (∑ z ∈ absent F x ∩ absent F y, recipWeight F k z) =
      (∑ z ∈ univ.filter (fun z => z ∈ common F x y), recipWeight F k z) +
      (nonMass F k x + nonMass F k y) := by
    have aux : absent F x ∩ absent F y =
        univ.filter (fun z => ¬F.Adj x z ∧ ¬F.Adj y z) := by ext; simp
    rw [aux]
    unfold mass nonMass
    simp only [sum_filter,← sum_add_distrib]
    apply sum_congr rfl
    intro z _
    by_cases ex : F.Adj x z <;> by_cases ey : F.Adj y z <;> simp [common,ex,ey]
  linarith only [p,h x y e]

theorem ReciprocalLinks.weighted_inside (h : ReciprocalLinks F k) :
    (∑ z, (insideArcs F z : ℝ) * recipWeight F k z) ≤ edgeError F k := by
  have raw : (∑ x, ∑ y ∈ outNbr F x, (mass F k - 1 +
      ∑ z ∈ absent F x ∩ absent F y, recipWeight F k z)) ≤
      ∑ x, ∑ y ∈ outNbr F x, (nonMass F k x + nonMass F k y) :=
    sum_le_sum fun _ _ => sum_le_sum fun _ hy => h.edge_overlap ((mem_outNbr F).mp hy)
  simp only [sum_add_distrib] at raw
  have rev : (∑ x, ∑ y ∈ outNbr F x, nonMass F k y) =
      ∑ x, ∑ _y ∈ outNbr F x, nonMass F k x :=
    sum_reverse (R := F.Adj) (fun _ _ e => e.symm) (fun _ y => nonMass F k y)
  rw [rev,← two_mul,overlap_double] at raw
  simp only [sum_const,nsmul_eq_mul,← sum_mul] at raw
  unfold edgeError
  rw [arcs_count,Nat.cast_sum]
  exact le_sub_iff_add_le'.mpr raw

end Erdos917
