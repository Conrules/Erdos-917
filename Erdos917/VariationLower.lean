import Erdos917.VariationInsert

/-!
# A lower bound for the triangle mass forced by each available vertex
-/

namespace Erdos917.Variation
open Finset SimpleGraph
open scoped Classical

noncomputable section

open Charge

variable {V I : Type*} [Fintype V] {F : Network V I} {d : Rates} {x y z : V}
  {S U W : Finset V} {w g : V → ℝ} {a r q : ℝ}

def share (F : Network V I) (d : Rates) (w : V → ℝ) (x y z : V) : ℝ :=
  if y ∈ localPart F x then w y*(F.unitCost d y z*w z) else 0

theorem share_nn (F : Network V I) (d : Rates) (non : ∀ v, 0 ≤ w v) (x y z : V) :
    0 ≤ share F d w x y z := by
  unfold share
  split
  · exact mul_nonneg (non y) (mul_nonneg (cost_range _ _ _ _).1 (non z))
  exact le_rfl

theorem share_sum (s : Best F d a U w) (ha : 0 < a) (hx : 0 < w x) :
    (∑ y, ∑ z, share F d w x y z) ≤ 2 := by
  have row (y : V) (_ : y ∈ univ) : (∑ z, share F d w x y z) ≤
      if y ∈ localPart F x then w y else 0 := by
    by_cases e : y ∈ localPart F x
    · simp only [share,if_pos e,← mul_sum]
      rcases (s.non y).eq_or_lt with u|u
      · rw [← u,zero_mul]
      exact mul_le_of_le_one_right u.le (s.price ha u)
    simp [share,e]
  have total := sum_le_sum row
  rw [← sum_filter,show univ.filter (fun y => y ∈ localPart F x) = localPart F x
    by ext; simp] at total
  exact total.trans (local_mass s ha hx)

theorem drop_pair (F : Network V I) (d : Rates) (non : ∀ v, 0 ≤ w v) (x y z : V) :
    w x*(F.unitCost d y z*(dropAt F w x y*dropAt F w x z)) ≤
      w x*share F d w x y z+w x*share F d w x z y+
        triple (hot F) w x y z+triple F.mixed w x y z := by
  have a := mul_nonneg (non x) (share_nn F d non x y z)
  have b := mul_nonneg (non x) (share_nn F d non x z y)
  have c := triple_nn (hot F) non x y z
  have e := triple_nn F.mixed non x y z
  have zero := add_nonneg (add_nonneg (add_nonneg a b) c) e
  by_cases l : y ∈ region F x
  swap
  · rw [dropAt,if_neg l,zero_mul,mul_zero,mul_zero]
    exact zero
  rw [dropAt,if_pos l]
  by_cases r : z ∈ region F x
  swap
  · rw [dropAt,if_neg r,mul_zero,mul_zero,mul_zero]
    exact zero
  rw [dropAt,if_pos r,neg_mul_neg]
  by_cases p : y ∈ localPart F x
  · have s : share F d w x y z = w y*(F.unitCost d y z*w z) := if_pos p
    rw [s]
    linarith only [b,c,e]
  by_cases q : z ∈ localPart F x
  · have s : share F d w x z y = w z*(F.unitCost d z y*w y) := if_pos q
    rw [s,cost_sym F d z y]
    linarith only [a,c,e]
  by_cases u : F.graph.Adj y z
  · obtain ⟨outY,xy⟩ := near_mem.mp ((mem_union.mp l).resolve_left p)
    obtain ⟨outZ,xz⟩ := near_mem.mp ((mem_union.mp r).resolve_left q)
    have ub : w x*(F.unitCost d y z*(w y*w z)) ≤ w x*w y*w z := by
      have k := mul_le_of_le_one_left (mul_nonneg (non y) (non z)) (cost_range F d y z).2
      exact (mul_le_mul_of_nonneg_left k (non x)).trans_eq (by ring)
    rcases ordinary_triangle xy xz u (in_away.mp outY) (in_away.mp outZ) with h|h
    · rw [triple,if_pos h]
      linarith only [a,b,e,ub]
    have hit : triple F.mixed w x y z = w x*w y*w z := if_pos h
    linarith only [a,b,c,ub,hit]
  rw [Network.unitCost,if_neg u,zero_mul,mul_zero]
  exact zero

theorem lower (s : Best F d a U w) (ha : 0 < a) (cap : ∀ v, 2*w v ≤ 1) :
    45*(∑ x, w x) ≤ total (hot F) w + total F.mixed w := by
  have one (x : V) (_ : x ∈ univ) :
      45*w x ≤ (∑ y, ∑ z, triple (hot F) w x y z)+(∑ y, ∑ z, triple F.mixed w x y z) := by
    rcases (s.non x).eq_or_lt with e|hx
    · rw [← e,mul_zero]
      exact add_nonneg (sum_nonneg fun y _ => sum_nonneg fun z _ => triple_nn _ s.non x y z)
        (sum_nonneg fun y _ => sum_nonneg fun z _ => triple_nn _ s.non x y z)
    have h := sum_le_sum (s:=univ) fun y _ => sum_le_sum (s:=univ) fun z _ =>
      drop_pair F d s.non x y z
    simp only [sum_add_distrib,← mul_sum] at h
    rw [sum_comm (f:=fun y z => share F d w x z y)] at h
    have u := mul_le_mul_of_nonneg_left (drop_cost s ha hx cap) hx.le
    unfold Network.penalty at u
    linarith only [h,u,mul_le_mul_of_nonneg_left (share_sum s ha hx) hx.le]
  have h := sum_le_sum one
  rwa [← mul_sum,sum_add_distrib] at h

end

end Erdos917.Variation
