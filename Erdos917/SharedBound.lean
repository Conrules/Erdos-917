import Erdos917.SharedBudget
import Erdos917.SharedQuadratic
import Erdos917.ContactCost

/-!
# A single quadratic inequality for both sets of exterior witnesses

Choose a cheapest common neighbor. Its excess covers the cost of
replacing the union of neighborhoods by a lower bound that involves
the third greedy cost. The case of no common neighbors is immediate.
-/

namespace Erdos917.Accounts
open SimpleGraph Finset
open scoped Classical

noncomputable def Data.reserve (t : Data) :=
  t.n + t.u - t.d.c - (t.sum+t.u-t.n-t.z) - t.a.m - t.b.m - 2*t.d.o

def SharedBound (t : Data) : Prop :=
  0 ≤ 6*t.left-t.u*(6*t.reserve-2*(t.d.y-t.d.q)-4*t.b.c)+
    (t.u+(t.d.y-t.d.q)-t.b.c)*(t.u+(t.d.y-t.d.q)-t.b.c)

theorem Sound.reserve_eq {t : Data} (h : Sound t) :
    t.reserve = t.a.y+t.b.y+t.d.y+2*t.u-t.d.c-t.a.m-t.b.m-2*t.d.o := by
  unfold Data.reserve
  have eq : t.sum = t.a.c+t.b.c+t.d.c := rfl
  linarith only [eq,h.overlap,h.a.count,h.b.count,h.d.count]

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {a b c : V}

theorem shared_of_shores (h : GreedyTriangle F a b c) (crit : EdgeCritical G 5)
    (pair : Coupled G F) (le : F ≤ G) (low : totalCost F 4 < 0.398*(Fintype.card V : ℝ)^2)
    {m₁ b₁ q₁ m₂ b₂ q₂ m₃ b₃ q₃ : ℕ}
    (u₁ : ShoreData G F a (shore F a b c) m₁ b₁ q₁)
    (u₂ : ShoreData G F b (shore F b c a) m₂ b₂ q₂)
    (u₃ : ShoreData G F c (shore F c a b) m₃ b₃ q₃) :
    SharedBound (graphData F a b c m₁ b₁ q₁ m₂ b₂ q₂ m₃ b₃ q₃) := by
  let t := graphData F a b c m₁ b₁ q₁ m₂ b₂ q₂ m₃ b₃ q₃
  have ok : Sound t := sound_of_shores h crit pair le low u₁ u₂ u₃
  change SharedBound t
  by_cases non : (common3 F a b c).Nonempty
  case neg =>
    have zero : t.u = 0 := by simp only [t,graphData,not_nonempty_iff_eq_empty.mp non,card_empty,
      Nat.cast_zero]
    unfold SharedBound
    rw [zero,zero_mul,sub_zero]
    exact add_nonneg (mul_nonneg (by norm_num) ok.baseline) (mul_self_nonneg _)
  obtain ⟨w,hw,minimum⟩ := exists_min_image _ (cost F 4) non
  have p := h.toAnchorTriple
  obtain ⟨W,x⟩ := u₁.assigned b le inter_subset_left (p.reached_set crit pair.narrow le)
  obtain ⟨X,y⟩ := u₂.assigned a le inter_subset_left (p.rotate.reached_set crit pair.narrow le)
  let P := W ∩ contact G (common3 F a b c)
  let Q := X ∩ contact G (common3 F a b c)
  let e := cost F 4 w - cost F 4 c
  let z : ℝ := (reached G F c a b).card
  have group : SharedGroup G F a b c P Q := shared_group p crit pair le hw x y
  have cnt := ContactCount.two_sum p crit pair.narrow le x y
  have degree := p.contact_cost crit pair.narrow le hw
  have n := out_lack F w
  have add : ((shore F a b c).card : ℝ) + (shore F b c a).card + (shore F c a b).card +
      2 * (common3 F a b c).card ≤
      cost F 4 w + m₁ + m₂ + 2 * (overlap F a b + 5 : ℝ) + (P.card : ℝ) + Q.card + z := by
    unfold cost P Q z
    norm_cast
    omega
  have bound : t.reserve-e ≤ (P.card : ℝ)+Q.card+z := by
    rw [ok.reserve_eq]
    simp only [t,graphData,side,e]
    linarith only [add]
  have fit : z ≤ t.d.y-t.d.q := by
    have size := (u₃.hit_bound p.rotate.rotate crit pair.narrow le).2
    apply le_sub_iff_add_le.mpr
    simp only [t,graphData,side,z]
    exact_mod_cast size
  refine shared_quadratic ok.u0 (by positivity) fit bound (group.nonneg h) (group.square h) ?_
  have base := group.nested_with h minimum
  unfold shoreExtra at base
  simp only [Data.left,Data.base,t,graphData,side,e]
  rw [shore_swap F b c a]
  linarith only [base]

end Erdos917.Accounts
