import Erdos917.PrivateBatch
import Erdos917.LinkCap
import Erdos917.SparseSubsets
import Erdos917.TriangleCounts

/-!
# Common nonneighbors on private edges

For each target x and its witness p x we count common nonneighbors
in both the target set and the image of the witness map. Summing
the second count retains the ordered missing pairs in the image.
The private edges need only be present in the original graph.
-/

namespace Erdos917.PrivateBatch
open Finset SimpleGraph EdgeRows
open scoped Classical

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {a x : V} {A T X : Finset V}
    {p : V → V} {d r : ℝ}

theorem overlap_bound (w : PrivateBatch G F a A T X p) (le : F ≤ G) (hx : x ∈ X) :
    T.card + lackIn F (X.image p) (p x) ≤ overlap F x (p x) + 2 := by
  let P := X.image p
  let Q := P.filter fun z => ¬ F.Adj (p x) z
  have dis : Disjoint (T.erase x) (Q.erase (p x)) :=
    w.sep.mono ((erase_subset _ _).trans w.targets.sub) ((erase_subset _ _).trans
      (filter_subset _ _))
  have sub : T.erase x ∪ Q.erase (p x) ⊆ absent F x ∩ absent F (p x) := by
    intro y hy
    rw [mem_inter,mem_absent,mem_absent]
    rcases mem_union.mp hy with m | m
    · obtain ⟨ne,ty⟩ := mem_erase.mp m
      exact ⟨fun e => w.targets.ind _ (w.sub hx) _ ty (le e),
        fun e => ne (w.only x hx _ ty (le e.symm))⟩
    obtain ⟨ne,cy⟩ := mem_erase.mp m
    obtain ⟨mem,miss⟩ := mem_filter.mp cy
    obtain ⟨z,hz,rfl⟩ := mem_image.mp mem
    exact ⟨fun e => ne (congrArg p (w.only z hz _ (w.sub hx) (le e)).symm),miss⟩
  have raw := card_le_card sub
  rw [card_union_of_disjoint dis] at raw
  have u := pred_card_le_card_erase (s := T) (a := x)
  have v := pred_card_le_card_erase (s := Q) (a := p x)
  change T.card + Q.card ≤ (absent F x ∩ absent F (p x)).card + 2
  omega

theorem edge_price (w : PrivateBatch G F a A T X p) (le : F ≤ G) (hx : x ∈ X)
    (cap : ((link F x (p x)).card : ℝ) + d ≤ (1-r) * Fintype.card V) (small : r ≤ 1) :
    d + r*(Fintype.card V+2) + (T.card : ℝ) + lackIn F (X.image p) (p x) ≤
      cost F 4 x + cost F 4 (p x) := by
  have eq : link F x (p x) = outNbr F x ∩ outNbr F (p x) := by
    ext z
    simp
  have count : ((link F x (p x)).card : ℝ) + lack F x + lack F (p x) =
      Fintype.card V + (overlap F x (p x) : ℝ) := by
    rw [eq]
    exact_mod_cast pair_count F x (p x)
  have paid : (T.card : ℝ) + lackIn F (X.image p) (p x) ≤
      overlap F x (p x) + (2 : ℝ) := by exact_mod_cast w.overlap_bound le hx
  unfold cost
  linarith only [small,cap,count,paid]

theorem image_price (w : PrivateBatch G F a A T X p) (le : F ≤ G)
    (cap : ∀ x y, G.Adj x y → ((link F x y).card : ℝ) + d ≤ (1-r)*Fintype.card V)
    (small : r ≤ 1) :
    X.card * (d + r*(Fintype.card V+2) + (T.card : ℝ)) + holes F (X.image p) (X.image p) ≤
      (∑ z ∈ X, cost F 4 z) + ∑ z ∈ X.image p, cost F 4 z := by
  have raw := sum_le_sum (s := X) fun x hx => w.edge_price le hx (cap _ _ (w.edge x hx)) small
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,sum_add_distrib] at raw
  rw [holes,sum_image w.inj,sum_image w.inj,Nat.cast_sum]
  exact raw

theorem total_price (w : PrivateBatch G F a A T X p) (le : F ≤ G)
    (crit : EdgeCritical G 5) (pair : Coupled G F)
    (cap : ∀ x y, G.Adj x y → ((link F x y).card : ℝ) + d ≤ (1-r)*Fintype.card V)
    (small : r ≤ 1) :
    X.card * (d + r*(Fintype.card V+2) + (T.card : ℝ)) + (X.card : ℝ)^2/4 ≤
      (∑ z ∈ X, cost F 4 z) + ∑ z ∈ X.image p, cost F 4 z := by
  have low := pair.sparse_four crit le (X.image p)
  unfold SparseLevel at low
  rw [card_image_iff.mpr w.inj] at low
  push_cast at low
  linarith only [w.image_price le cap small,low]

end Erdos917.PrivateBatch
