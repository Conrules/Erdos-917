import Erdos917.PairedSelection
import Erdos917.WeightedShared
import Erdos917.CombinedLoss

/-!
# A weighted bound for the two visible selections

Only one copy of the pair overlap and one copy of the triple
overlap are needed. The loss on the third shore is retained.
The parameter k can be any real number at least one.
-/

namespace Erdos917.Accounts
open SimpleGraph Finset
open scoped Classical

noncomputable def Data.jointAllowance (t : Data) :=
  t.n+t.u-t.d.c-(t.sum+t.u-t.n)-t.a.m-t.b.m-t.d.o

def JointBound (t : Data) (l : Loss) : Prop :=
  ∀ k : ℝ, 1 ≤ k →
    0 ≤ 6*k*t.left - k*t.u*(6*t.jointAllowance-2*(t.d.y-t.d.q)-4*t.b.c) +
      (k*t.u+(t.d.y-t.d.q)-t.b.c)*(k*t.u+(t.d.y-t.d.q)-t.b.c) - 2*k*l.f

theorem Sound.allowance_eq {t : Data} (h : Sound t) :
    t.jointAllowance =
      t.a.y+t.b.y+t.d.y+2*t.u-t.d.c-t.a.m-t.b.m-t.d.o-t.z := by
  unfold Data.jointAllowance
  have eq : t.sum = t.a.c+t.b.c+t.d.c := rfl
  linarith only [eq,h.overlap,h.a.count,h.b.count,h.d.count]

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {a b c : V}

theorem joint_of_shores (h : GreedyTriangle F a b c) (crit : EdgeCritical G 5)
    (pair : Coupled G F) (le : F ≤ G) (low : totalCost F 4 < 0.398*(Fintype.card V : ℝ)^2)
    {m₁ b₁ q₁ m₂ b₂ q₂ m₃ b₃ q₃ : ℕ}
    (u₁ : ShoreData G F a (shore F a b c) m₁ b₁ q₁)
    (u₂ : ShoreData G F b (shore F b c a) m₂ b₂ q₂)
    (u₃ : ShoreData G F c (shore F c a b) m₃ b₃ q₃) :
    JointBound (graphData F a b c m₁ b₁ q₁ m₂ b₂ q₂ m₃ b₃ q₃) (losses G F c a b m₃ q₃) := by
  let t := graphData F a b c m₁ b₁ q₁ m₂ b₂ q₂ m₃ b₃ q₃
  have ok : Sound t := sound_of_shores h crit pair le low u₁ u₂ u₃
  change JointBound t _
  intro k hk
  by_cases non : (common3 F a b c).Nonempty
  case neg =>
    have zero : t.u = 0 := by simp only [t,graphData,not_nonempty_iff_eq_empty.mp non,card_empty,
      Nat.cast_zero]
    have free : (losses G F c a b m₃ q₃).f = 0 := by
      simp only [losses,common3_rotate F b c a,common3_rotate F a b c,
        not_nonempty_iff_eq_empty.mp non,card_empty,Nat.cast_zero,zero_mul]
    simp only [zero,free,mul_zero,zero_mul,sub_zero,zero_add]
    have pos : 0 ≤ k := le_trans zero_le_one hk
    exact add_nonneg (mul_nonneg (by positivity) ok.baseline) (mul_self_nonneg _)
  obtain ⟨w,hw,minimum⟩ := exists_min_image _ (cost F 4) non
  have p := h.toAnchorTriple
  obtain ⟨W,x⟩ := u₁.selection le inter_subset_left (p.reached_set crit pair.narrow le)
  obtain ⟨X,y⟩ := u₂.selection le inter_subset_left (p.rotate.reached_set crit pair.narrow le)
  let P := visiblePart F b W ∩ contact G (common3 F a b c)
  let Q := visiblePart F a X ∩ contact G (common3 F a b c)
  let e := cost F 4 w - cost F 4 c
  let z : ℝ := (reached G F c a b).card
  have group : SharedGroup G F a b c P Q := shared_group p crit pair le hw (x.assigned b) (y.assigned a)
  have cnt := ContactCount.paired_sum p crit pair le x y
  have degree := p.contact_cost crit pair.narrow le hw
  have n := out_lack F w
  have add : ((shore F a b c).card : ℝ) + (shore F b c a).card + (shore F c a b).card +
      2 * (common3 F a b c).card ≤
      cost F 4 w + m₁ + m₂ + (overlap F a b + 5 : ℝ) + ((missesThree F a b c).card + 5 : ℝ) + (P.card : ℝ) + Q.card + z := by
    unfold cost P Q z
    norm_cast
    omega
  have bound : t.jointAllowance-e ≤ (P.card : ℝ)+Q.card+z := by
    rw [ok.allowance_eq]
    simp only [t,graphData,side,e]
    linarith only [add]
  have fit : z ≤ t.d.y-t.d.q := by
    have size := (u₃.hit_bound p.rotate.rotate crit pair.narrow le).2
    apply le_sub_iff_add_le.mpr
    simp only [t,graphData,side,z]
    exact_mod_cast size
  have loss : (losses G F c a b m₃ q₃).f = t.u*((t.d.y-t.d.q)-z) := by
    simp only [losses,t,graphData,side,reachLoss,z]
    rw [common3_rotate F b c a,common3_rotate F a b c]
  refine weighted_shared ok.u0 (by positivity) fit bound (group.nonneg h) (group.square h) ?_ loss hk
  have base := group.nested_with h minimum
  unfold shoreExtra at base
  simp only [Data.left,Data.base,t,graphData,side,e]
  rw [shore_swap F b c a]
  linarith only [base]

end Erdos917.Accounts
