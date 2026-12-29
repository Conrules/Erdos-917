import Erdos917.PoolMatch
import Erdos917.PoolExtract

/-!
# A matching reserve on an arbitrary extension of one shore
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {a b c x y : V}
    {A W X D U B I : Finset V} {α β d L R w t m T H p q : ℝ}

theorem ShoreData.pool_reserve {m i q τ : ℕ} {u : ℝ}
    (s : ShoreData G F a (shore F a b c) m i q)
    (tr : AnchorTriple F a b c) (crit : EdgeCritical G 5) (scr : Screened G F)
    (rate : TriangleRate F τ) (minimum : ∀ x, u ≤ cost F 4 x)
    (big : 3 ≤ (shore F a b c).card)
    (sub : shore F a b c ⊆ W) (seen : ∀ x ∈ W, F.Adj b x)
    (floor : ∀ x ∈ W, cost F 4 a ≤ cost F 4 x) :
    PoolReserve F W (cost F 4 a) m (pairPrice F a b c)
      (u+(τ:ℝ)/1000*(Fintype.card V+2)-2*cost F 4 a-cost F 4 b) := by
  obtain ⟨J,v,size⟩ := s.exactCover big
  obtain ⟨_,col⟩ := (shore_anchors tr.ab tr.ac tr.bc).binary crit scr.le scr.narrow
  obtain ⟨_,mat⟩ := v.matching col
  have p := tr.pair_weights crit scr.toCoupled scr.le (fun x hx => floor x (sub hx))
  refine pool_reserve_of_matching mat (congrArg Nat.cast size) sub floor p.original ?_ ?_ a
  · intro z hz x hx zx
    have tri : AnchorTriple F b z x := ⟨seen _ hz,seen _ hx,zx⟩
    linarith only [rate tri minimum]
  intro z hz x hx y hy xy zx zy
  have raw := marked_cost crit scr.toCoupled scr.le (seen _ hz)
    (seen _ (sub hx)) zx (seen _ (sub hy)) zy xy
  unfold pairPrice
  linarith only [raw,rate tr minimum]

end Erdos917
