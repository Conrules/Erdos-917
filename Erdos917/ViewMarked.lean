import Erdos917.PairedNeighbors
import Erdos917.ViewDiscount

/-!
# Retaining one slot for each matched pair at a cheapest triangle
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {a b c z : V}
    {m i q : ℕ} {d w t : ℝ}

theorem ShoreData.discounted (s : ShoreData G F a (shore F a b c) m i q)
    (p : AnchorTriple F a b c) (crit : EdgeCritical G 5)
    (pair : Coupled G F) (le : F ≤ G)
    (floor : ∀ v ∈ shore F a b c, cost F 4 a ≤ cost F 4 v)
    (bz : F.Adj b z) (ht : 0 ≤ t) (lim : t+cost F 4 z ≤ cost F 4 c)
    (one : ∀ x ∈ shore F a b c, F.Adj z x → t ≤ cost F 4 x-cost F 4 a)
    (price : w = pairPrice F a b c ∨ w = pairPrice F a c b) :
    ((((shore F a b c).filter (F.Adj z)).card:ℝ)-m)*t ≤
      extraCost F (shore F a b c) (cost F 4 a) - m*w := by
  have weights := p.pair_weights crit pair le floor
  have pay (x) (hx : x ∈ shore F a b c) (y) (hy : y ∈ shore F a b c)
      (xy : G.Adj x y) :
      w ≤ cost F 4 x-cost F 4 a+(cost F 4 y-cost F 4 a) := by
    rcases price with rfl|rfl
    · exact weights.original x hx y hy xy
    obtain ⟨bx,cx⟩ := ((mem_shore F).mp hx).2.2
    obtain ⟨by',cy⟩ := ((mem_shore F).mp hy).2.2
    unfold pairPrice
    linarith only [marked_cost crit pair le p.bc.symm cx bx cy by' xy]
  have two (x) (hx : x ∈ shore F a b c) (y) (hy : y ∈ shore F a b c)
      (xy : G.Adj x y) (zx : F.Adj z x) (zy : F.Adj z y) :
      w+t ≤ cost F 4 x - cost F 4 a + (cost F 4 y - cost F 4 a) := by
    have bx := ((mem_shore F).mp hx).2.2.1
    have by' := ((mem_shore F).mp hy).2.2.1
    rcases price with rfl|rfl <;> unfold pairPrice
    · linarith only [marked_cost crit pair le bz bx zx by' zy xy,lim]
    linarith only [marked_cost crit pair le bz.symm zx bx zy by' xy,lim,ht]
  by_cases big : 3 ≤ (shore F a b c).card
  · obtain ⟨I,hi,size⟩ := s.exactCover big
    obtain ⟨_,col⟩ := (shore_anchors p.ab p.ac p.bc).binary crit le pair.narrow
    obtain ⟨_,mat⟩ := hi.matching col
    have v := mat.paired_neighbors weights.nonneg pay one two ht
    rw [size] at v
    unfold extraCost
    linarith only [v]
  have fit := s.targets (shore F a b c) (Subset.refl _) fun h => (big h).elim
  have zero : m = 0 := by have := s.cover.trans s.rank; omega
  rw [zero,Nat.cast_zero,zero_mul,sub_zero,sub_zero]
  rw [← nsmul_eq_mul,← sum_const]
  exact (sum_le_sum fun _ hx => one _ (mem_filter.mp hx).1 (mem_filter.mp hx).2).trans
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ hx _ => weights.nonneg _ hx))

end Erdos917
