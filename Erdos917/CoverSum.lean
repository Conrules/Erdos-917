import Erdos917.CoverCap

/-!
# Splitting the two orientations of a shore edge

Let I be a maximum stable set. If x runs over the complement,
d(x) counts all its neighbors and k(x) just those in I. The sum
of d+k counts every internal edge exactly twice.
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} {G F : SimpleGraph V} {A I : Finset V}

theorem MaxStable.cover_sum (s : MaxStable G A I) (le : F ≤ G) :
    internalArcs F A = ∑ x ∈ A \ I,
      (((A.filter (F.Adj x)).card : ℝ) + (I.filter (F.Adj x)).card) := by
  have eq : (∑ x ∈ I, ((A.filter (F.Adj x)).card : ℝ)) =
      ∑ x ∈ A \ I, ((I.filter (F.Adj x)).card : ℝ) := by
    have rel (x : V) (hx : x ∈ I) : A.filter (F.Adj x) = (A \ I).filter (F.Adj x) := by
      ext y
      simp only [mem_filter,mem_sdiff]
      constructor
      · exact fun h => ⟨⟨h.1,fun hy => s.ind _ hx _ hy (le h.2)⟩,h.2⟩
      exact fun h => ⟨h.1.1,h.2⟩
    have flip : (∑ x ∈ I, ∑ _y ∈ (A \ I).filter (F.Adj x), (1 : ℝ)) =
        ∑ x ∈ A \ I, ∑ _y ∈ I.filter (F.Adj x), (1 : ℝ) := by
      simp only [sum_filter]
      rw [sum_comm]
      refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
      rw [adj_comm]
    rw [sum_congr (s₁ := I) rfl (fun x hx => congrArg (fun T : Finset V => (T.card : ℝ))
      (rel x hx))]
    simpa only [sum_const,nsmul_eq_mul,mul_one] using flip
  rw [← internal_degree_sum,sum_add_distrib,← eq,sum_sdiff s.sub]

theorem neighbor_difference (F : SimpleGraph V) (sub : I ⊆ A) (x : V) :
    ((I.filter (F.Adj x)).card : ℝ) ≤ (A.filter (F.Adj x)).card ∧
    ((A.filter (F.Adj x)).card : ℝ) ≤ (I.filter (F.Adj x)).card + (A \ I).card := by
  have inc : I.filter (F.Adj x) ⊆ A.filter (F.Adj x) := filter_subset_filter _ sub
  have out : A.filter (F.Adj x) \ I.filter (F.Adj x) ⊆ A \ I := by
    intro y hy
    obtain ⟨mem,no⟩ := mem_sdiff.mp hy
    exact mem_sdiff.mpr ⟨(mem_filter.mp mem).1,fun h => no (mem_filter.mpr
      ⟨h,(mem_filter.mp mem).2⟩)⟩
  have len := card_sdiff_add_card_eq_card inc
  have low := card_le_card inc
  have high := card_le_card out
  exact_mod_cast (show (I.filter (F.Adj x)).card ≤ (A.filter (F.Adj x)).card ∧
    (A.filter (F.Adj x)).card ≤ (I.filter (F.Adj x)).card + (A \ I).card by omega)

/-- The square on the left involves d+k, even when the private
estimate is only available on k observers. -/
theorem observer_square {k d t δ : ℝ} (lo : k ≤ d) (hi : d ≤ k+t)
    (pay : k * (d-t) ≤ δ) : (d+k-t)^2 ≤ t^2 + 4*δ := by
  have diff : 0 ≤ (d-k) * (2*t-(d-k)) :=
    mul_nonneg (sub_nonneg.mpr lo) (by linarith only [lo,hi])
  linarith only [diff,pay]

theorem observer_tangent {k d t δ : ℝ} (lo : k ≤ d) (hi : d ≤ k+t)
    (pay : k * (d-t) ≤ δ) (r m : ℝ) :
    2*r*m*(d+k) ≤ 2*r*m*t + r^2*m^2 + t^2 + 4*δ := by
  linarith only [observer_square lo hi pay,sq_nonneg (d+k-t-r*m)]

end Erdos917
