import Erdos917.PairedNeighbors

/-!
# The marked cost available when an exterior vertex sees a matched pair
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {a b c z : V}
    {m i q τ : ℕ} {u t : ℝ}

theorem ShoreData.paired_neighbors (s : ShoreData G F a (shore F a b c) m i q)
    (p : AnchorTriple F a b c) (crit : EdgeCritical G 5)
    (scr : Screened G F) (rate : TriangleRate F τ) (min : ∀ v, u ≤ cost F 4 v)
    (floor : ∀ v ∈ shore F a b c, cost F 4 a ≤ cost F 4 v)
    (bz : F.Adj b z) (ht : 0 ≤ t)
    (lim : t + (cost F 4 z - cost F 4 a) ≤
      u + (τ:ℝ)/1000 * (Fintype.card V+2) - 2*cost F 4 a - cost F 4 b) :
    m*pairPrice F a b c + ((((shore F a b c).filter (F.Adj z)).card:ℝ)-m)*t ≤
      extraCost F (shore F a b c) (cost F 4 a) := by
  have w := p.pair_weights crit scr.toCoupled scr.le floor
  have one (x) (hx : x ∈ shore F a b c) (zx : F.Adj z x) :
      t ≤ cost F 4 x - cost F 4 a := by
    have tri : AnchorTriple F b z x := ⟨bz,((mem_shore F).mp hx).2.2.1,zx⟩
    linarith only [rate tri min,lim]
  have two (x) (hx : x ∈ shore F a b c) (y) (hy : y ∈ shore F a b c)
      (xy : G.Adj x y) (zx : F.Adj z x) (zy : F.Adj z y) :
      pairPrice F a b c + t ≤ cost F 4 x - cost F 4 a + (cost F 4 y - cost F 4 a) := by
    have raw := marked_cost crit scr.toCoupled scr.le bz ((mem_shore F).mp hx).2.2.1 zx
      ((mem_shore F).mp hy).2.2.1 zy xy
    unfold pairPrice
    linarith only [raw,rate p min,lim]
  by_cases big : 3 ≤ (shore F a b c).card
  · obtain ⟨I,hi,size⟩ := s.exactCover big
    obtain ⟨_,col⟩ := (shore_anchors p.ab p.ac p.bc).binary crit scr.le scr.narrow
    obtain ⟨_,mat⟩ := hi.matching col
    have v := mat.paired_neighbors w.nonneg w.original one two ht
    rwa [size] at v
  have fit := s.targets (shore F a b c) (Subset.refl _) fun h => (big h).elim
  have zero : m = 0 := by have := s.cover.trans s.rank; omega
  rw [zero,Nat.cast_zero,zero_mul,zero_add,sub_zero]
  rw [← nsmul_eq_mul,← sum_const]
  exact (sum_le_sum fun _ hx => one _ (mem_filter.mp hx).1 (mem_filter.mp hx).2).trans
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ hx _ => w.nonneg _ hx))

end Erdos917
