import Erdos917.PairArcs

/-!
# A price for edges that survive in a spanning subgraph

For an edge of G pay w from its two endpoint weights. Each retained
edge requires an additional d. Every pair of opposite cross edges
thus costs 2d after the two mandatory matching payments.
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} {G F : SimpleGraph V} {A I : Finset V} {f : V → V}
    {b : V → Fin 5} {a : V → ℝ} {w d : ℝ} {x y : V}

structure PairWeights (G F : SimpleGraph V) (A : Finset V) (a : V → ℝ) (w d : ℝ) : Prop where
  nonneg : ∀ x ∈ A, 0 ≤ a x
  original : ∀ x ∈ A, ∀ y ∈ A, G.Adj x y → w ≤ a x + a y
  retained : ∀ x ∈ A, ∀ y ∈ A, F.Adj x y → w+d ≤ a x + a y

noncomputable def pairSlack (a : V → ℝ) (f : V → V) (w : ℝ) (x : V) :=
  a x + a (f x) - w

theorem PairWeights.paid (p : PairWeights G F A a w d) (s : CoverMatch G A I f)
    (hx : x ∈ A \ I) : 0 ≤ pairSlack a f w x :=
  sub_nonneg.mpr (p.original x (mem_sdiff.mp hx).1 _ (s.stable.sub (s.mate x hx)) (s.edge _ hx))

theorem PairWeights.internal (p : PairWeights G F A a w d) (s : CoverMatch G A I f)
    (le : F ≤ G) (col : BinaryOn G A b) (hd : 0 ≤ d)
    (hx : x ∈ A \ I) (hy : y ∈ A \ I) :
    2*d*pairEntry F f x y ≤ 2*d + pairSlack a f w x + pairSlack a f w y := by
  rcases s.pair_entry le col hx hy with one | ⟨both,xy,yx⟩
  · linarith only [p.paid s hx,p.paid s hy,mul_le_mul_of_nonneg_left one hd]
  have left := p.retained x (mem_sdiff.mp hx).1 _ (s.stable.sub (s.mate y hy)) xy
  have right := p.retained y (mem_sdiff.mp hy).1 _ (s.stable.sub (s.mate x hx)) yx
  rw [both]
  unfold pairSlack
  linarith only [left,right]

theorem PairWeights.outside (p : PairWeights G F A a w d) (s : CoverMatch G A I f)
    (hx : x ∈ A \ I) (hy : y ∈ I) :
    d*edgeEntry F x y ≤ pairSlack a f w x + a y := by
  unfold edgeEntry
  split
  · next e =>
      have raw := p.retained x (mem_sdiff.mp hx).1 _ (s.stable.sub hy) e
      unfold pairSlack
      linarith only [raw,p.nonneg _ (s.stable.sub (s.mate x hx))]
  rw [mul_zero]
  exact add_nonneg (p.paid s hx) (p.nonneg _ (s.stable.sub hy))

theorem CoverMatch.slack_sum (s : CoverMatch G A I f) (a : V → ℝ) (w : ℝ) :
    (∑ x ∈ A \ I, pairSlack a f w x) + (∑ y ∈ I \ (A \ I).image f, a y) =
    (∑ x ∈ A, a x) - (A \ I).card*w := by
  have inc : (A \ I).image f ⊆ I := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact s.mate _ hx
  rw [show (∑ x ∈ A, a x) = (∑ x ∈ A \ I, a x) + ∑ x ∈ I, a x from (sum_sdiff s.stable.sub).symm]
  have eq := sum_sdiff (f := a) inc
  rw [sum_image s.inj] at eq
  simp only [pairSlack,sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul]
  linarith only [eq]

end Erdos917
