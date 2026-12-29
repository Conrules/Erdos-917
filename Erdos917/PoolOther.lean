import Erdos917.PoolPiece
import Erdos917.PoolShore

/-!
# The unpaired vertices on the opposite shore
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {a b c x y : V}
    {A W X D U B I : Finset V} {α β d L R w t m T H p q : ℝ}

theorem ShoreData.unpaired_piece {j i k : ℕ}
    (s : ShoreData G F a (shore F a b c) j i k)
    (tr : AnchorTriple F a b c) (crit : EdgeCritical G 5) (scr : Screened G F)
    (big : 3 ≤ (shore F a b c).card) (dis : Disjoint (shore F a b c) D)
    (floor : ∀ x ∈ shore F a b c, cost F 4 a ≤ cost F 4 x)
    (pt : 0 < t)
    (cap : cost F 4 a-(shore F a b c).card+j+t ≤ R)
    (want : extraCost F (shore F a b c) (cost F 4 a)-j*pairPrice F a b c ≤
      (((shore F a b c).card:ℝ)-2*j-q)*t) :
    PoolPiece G F D (shore F a b c) R q := by
  let A := shore F a b c
  obtain ⟨U,sub,sz,fee,ind,deg⟩ :=
    s.pool_residual tr crit scr.toCoupled scr.le floor big
  obtain ⟨K,incl,cheap,cnt⟩ :=
    pool_cheap (fun x hx => floor x (sub hx)) fee t
  refine ⟨K,incl.trans sub,by linarith only [sz,le_of_mul_le_mul_right (cnt.trans want) pt],
    fun x hx y hy => ind _ (incl hx) _ (incl hy),?_⟩
  have fits : (A.card:ℝ) ≤ cost F 4 a :=
    (Nat.cast_le.mpr (card_le_card (show A ⊆ absent F a by
      simp only [A,subset_iff,mem_shore,mem_absent]; tauto))).trans
      (le_add_of_nonneg_right (by norm_num))
  intro x hx
  have bill := demand_cap F dis fits (floor _ (sub (incl hx)))
  have lim : truncated F A D x ≤ ((A.filter (F.Adj x)).card:ℝ) := min_le_left _ _
  have small : ((A.filter (F.Adj x)).card:ℝ) ≤ j := Nat.cast_le.mpr (deg x (incl hx))
  unfold A at lim small
  linarith only [cap,bill,lim,small,cheap x hx]

end Erdos917
