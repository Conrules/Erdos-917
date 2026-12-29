import Erdos917.InsideLeast

/-!
# Summing the common-neighborhood constraints over the whole matching
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

open Accounts EdgeRows

variable {V : Type*} [Fintype V] {F G : SimpleGraph V} {A I : Finset V} {f : V → V}
    {a : V → ℝ} {P c w d u h b r t : ℝ}


omit [Fintype V] in
theorem CoverMatch.ends_degree (s : CoverMatch G A I f) (F : SimpleGraph V) :
    ∑ x ∈ A \ I, (((A.filter (F.Adj x)).card : ℝ) + (A.filter (F.Adj (f x))).card)
      ≤ internalArcs F A := by
  let C := A \ I
  have away : Disjoint C (C.image f) := by
    apply Finset.disjoint_left.mpr
    intro y hy h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    exact (mem_sdiff.mp hy).2 (s.mate x hx)
  have sub : C ∪ C.image f ⊆ A := union_subset sdiff_subset
    (image_subset_iff.mpr fun _ hx => s.stable.sub (s.mate _ hx))
  let b (z : V) := ((A.filter (F.Adj z)).card : ℝ)
  change (∑ x ∈ C, (b x+b (f x))) ≤ _
  rw [sum_add_distrib,← sum_image s.inj,← sum_union away]
  have non (z : V) : 0 ≤ b z := Nat.cast_nonneg _
  have eq : ∑ z ∈ A, b z = internalArcs F A := by
    simp only [b,internal_degree_sum]
  exact (sum_le_sum_of_subset_of_nonneg sub fun z _ _ => non z).trans eq.le

theorem PairWeights.inside_all (p : PairWeights G F A a w d) (s : CoverMatch G A I f)
    (cap : CenterLimit G F P) (hi : ∀ z ∈ A, cost F 4 z - c ≤ a z)
    (count : u ≤ 0.2*(Fintype.card V + 2 : ℝ)+P+A.card-2*c-w) :
    ((A \ I).card : ℝ)*(u+4) ≤ (∑ z ∈ A, a z)-(A \ I).card*w + internalArcs F A := by
  have point (x : V) (hx : x ∈ A \ I) :
      u+4 ≤ pairSlack a f w x +
        (((A.filter (F.Adj x)).card : ℝ) + (A.filter (F.Adj (f x))).card) := by
    have bound : ((A.filter fun z => F.Adj x z ∨ F.Adj (f x) z).card : ℝ) ≤
        ((A.filter (F.Adj x)).card : ℝ) + (A.filter (F.Adj (f x))).card := by
      rw [filter_or]
      exact_mod_cast card_union_le (A.filter (F.Adj x)) (A.filter (F.Adj (f x)))
    unfold pairSlack
    linarith only [count,cap _ _ (s.edge x hx),hi x (mem_sdiff.mp hx).1,
      hi _ (s.stable.sub (s.mate x hx)),neighbor_union_count F x (f x) A,bound]
  have pay := sum_le_sum point
  rw [sum_const,nsmul_eq_mul,sum_add_distrib] at pay
  exact pay.trans (add_le_add (p.cover_slack s) (s.ends_degree F))

end Erdos917
