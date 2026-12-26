import Erdos917.MarkedCost

/-!
# Keeping the unmatched part of a stable set

Every matching edge accounts for at most one point of an independent
set D. Pay the compulsory charge on the matched pairs first. If the
remaining points in D each pay t, at least (|D|-m)t can be added
without using the same point twice.
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} {G F : SimpleGraph V} {A I D : Finset V} {f : V → V}

theorem CoverMatch.ends (s : CoverMatch G A I f) :
    Disjoint (A \ I) ((A \ I).image f) ∧ (A \ I) ∪ (A \ I).image f ⊆ A := by
  have inc : (A \ I).image f ⊆ I := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact s.mate _ hx
  exact ⟨disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp hx).2 (inc hy),
    union_subset sdiff_subset (inc.trans s.stable.sub)⟩

theorem CoverMatch.outside (s : CoverMatch G A I f)
    (ind : ∀ v ∈ D, ∀ w ∈ D, ¬G.Adj v w) :
    D.card ≤ (A \ I).card + (D \ ((A \ I) ∪ (A \ I).image f)).card := by
  let P := (A \ I) ∪ (A \ I).image f
  let t (v : V) : ℕ := if v ∈ D then 1 else 0
  have low : (P ∩ D).card ≤ (A \ I).card := by
    have e : (P ∩ D).card = ∑ v ∈ P, t v := by
      simp [t]
    rw [e,show P = (A \ I) ∪ (A \ I).image f from rfl,sum_union s.ends.1,
      sum_image s.inj,← sum_add_distrib]
    have each : ∀ x ∈ A \ I, t x + t (f x) ≤ 1 := by
      intro x hx
      unfold t
      split_ifs with h k
      · exact (ind _ h _ k (s.edge _ hx)).elim
      all_goals decide
    simpa using sum_le_sum each
  rw [inter_comm] at low
  have sub : D ∩ P ⊆ D := inter_subset_left
  have cnt := card_sdiff_add_card_eq_card sub
  rw [show D \ (D ∩ P) = D \ P by ext; simp] at cnt
  change D.card ≤ (A \ I).card + (D \ P).card
  omega

variable [Fintype V]

theorem CoverMatch.with_outside (s : CoverMatch G A I f)
    {r w t : ℝ} (ht : 0 ≤ t) (min : ∀ x ∈ A, r ≤ cost F 4 x)
    (pay : ∀ x ∈ A, ∀ y ∈ A, G.Adj x y → w ≤ (cost F 4 x - r) + (cost F 4 y - r))
    (sub : D ⊆ A) (ind : ∀ v ∈ D, ∀ u ∈ D, ¬G.Adj v u)
    (charge : ∀ z ∈ I ∩ D, t ≤ cost F 4 z - r) :
    (A \ I).card * w + ((D.card : ℝ) - (A \ I).card) * t ≤ extraCost F A r := by
  let P := (A \ I) ∪ (A \ I).image f
  have e := sum_le_sum (s := A \ I) fun x hx =>
    pay x (mem_sdiff.mp hx).1 _ (s.stable.sub (s.mate x hx)) (s.edge x hx)
  rw [sum_const,nsmul_eq_mul,sum_add_distrib] at e
  have matched : (A \ I).card * w ≤ extraCost F P r := by
    unfold extraCost P
    rw [sum_union s.ends.1,sum_image s.inj]
    exact e
  have inc : D \ P ⊆ I ∩ D := by
    intro z hz
    obtain ⟨mem,no⟩ := mem_sdiff.mp hz
    exact mem_inter.mpr ⟨by
      by_contra out
      exact no (mem_union_left _ (mem_sdiff.mpr ⟨sub mem,out⟩)),mem⟩
  have more := sum_le_sum (s := D \ P) fun z hz => charge z (inc hz)
  rw [sum_const,nsmul_eq_mul] at more
  have len : (D.card : ℝ) ≤ (A \ I).card + ((D \ P).card : ℝ) := by
    exact_mod_cast s.outside ind
  have rest : ((D.card : ℝ) - (A \ I).card) * t ≤ extraCost F (D \ P) r :=
    (mul_le_mul_of_nonneg_right (by linarith only [len]) ht).trans more
  have both : extraCost F (P ∪ (D \ P)) r ≤ extraCost F A r :=
    sum_le_sum_of_subset_of_nonneg (union_subset s.ends.2 (sdiff_subset.trans sub))
      fun x hx _ => sub_nonneg.mpr (min _ hx)
  have dis : Disjoint P (D \ P) :=
    disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp hy).2 hx
  unfold extraCost at both
  rw [sum_union dis] at both
  exact (add_le_add matched rest).trans both

end Erdos917
