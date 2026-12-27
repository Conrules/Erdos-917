import Erdos917.RefinedTriangle

/-!
# Integer forms for the two matching inequalities

All parameters are natural numbers. The factor 49 clears the
denominator from the chain bound.
-/

namespace Erdos917.Slots.Expanded
noncomputable section

def arcCapacity (i : ℕ) : Wide :=
  2 • widen (coverAt i * (sizeAt i-coverAt i)) - arcs i

def remainder (i j : ℕ) : Wide :=
  widen (excess i-coverAt i * markedGap i j)

def extraPairs (i : ℕ) : Wide :=
  widen (excess i) + arcs i - widen (need i) - lost i

def pairLine (i j k r : ℕ) : Lin :=
  7 • (r • coverAt i + 2 • (sizeAt i-coverAt i)) -
    k • (7 • costAt j-2 • X 0-4 • overlapAt i)

def pairRow (i j k r : ℕ) : Wide :=
  (196*r) • (widen (coverAt i * coverAt i) + k • remainder i j - arcs i) +
    widen (pairLine i j k r * pairLine i j k r)

def localLine (i j k r : ℕ) : Lin :=
  7 • (r • coverAt i + 2 • coverAt i + gap i) -
    k • (7 • costAt j-2 • X 0-4 • X 5)

def localRow (i j k r a : ℕ) : Wide :=
  (28*r*a) • (7 • (widen (coverAt i * coverAt i) - arcs i) +
    k • (7 • remainder i j + 2 • extraPairs i)) +
  (1+a) • (a • widen (localLine i j k r * localLine i j k r) +
    49 • (widen (gap i * gap i) + 4 • remainder i j))

def matchingRows (i j : ℕ) (ps : List (ℕ × ℕ)) (qs : List (ℕ × ℕ × ℕ)) : List Wide :=
  [arcCapacity i] ++ ps.map (fun k => pairRow i j k.1 k.2) ++
    qs.map (fun k => localRow i j k.1 k.2.1 k.2.2)

end
end Erdos917.Slots.Expanded

namespace Erdos917.Accounts.ExtraView
open Slots Slots.Expanded

variable {v : Values} {t : Data} {i j : ℕ} {s d : Side} {l : Loss} {p q f g : ℝ}

theorem capacity_row (a : ExtraView v t i s l p q)
    (h : l.J ≤ 2*s.m*(s.y-s.m)) : 0 ≤ (arcCapacity i).eval v := by
  simp only [arcCapacity,Form.eval_sub,Form.eval_scale,eval_widen,a.low,eval_product,a.cover,a.size,a.J]
  push_cast
  linarith only [h]

theorem remainder_eq (a : ExtraView v t i s l p q) (b : View t j d f g) :
    (remainder i j).eval v = s.D-s.m*(2*t.n-t.sum-s.c-d.c) := by
  simp only [remainder,eval_widen,a.low,Form.eval_sub,Form.eval_scale,markedGap,eval_product,
    a.cover,a.extra,t.X0,t.total,a.cost,b.cost]
  push_cast
  ring

theorem extra_pairs (a : ExtraView v t i s l p q) :
    (extraPairs i).eval v = s.D+l.J-s.demand t.u p q-l.f := by
  simp only [extraPairs,Form.eval_sub,Form.eval_add,eval_widen,a.low,a.extra,a.J,a.dem,a.f]

set_option maxHeartbeats 800000 in
theorem pair_row (a : ExtraView v t i s l p q) (b : View t j d f g)
    (h : MatchSide s l t.n t.sum d.c) (k r : ℕ) : 0 ≤ (pairRow i j k r).eval v := by
  simp only [pairRow,pairLine,Form.eval_sub,Form.eval_add,Form.eval_scale,eval_widen,a.low,
    eval_product,a.cover,a.size,a.J,a.over,a.remainder_eq b,b.cost,t.X0]
  push_cast
  linarith only [h.tangent k r (Nat.cast_nonneg _) (Nat.cast_nonneg _)]

set_option maxHeartbeats 1000000 in
theorem local_row (a : ExtraView v t i s l p q) (b : View t j d f g)
    (h : IncidentSide s l t.n t.sum t.z t.u p q d.c) (k r u : ℕ) :
    0 ≤ (localRow i j k r u).eval v := by
  simp only [localRow,localLine,Form.eval_sub,Form.eval_add,Form.eval_scale,eval_widen,a.low,
    eval_product,a.cover,a.margin,a.J,a.remainder_eq b,a.extra_pairs,b.cost,t.X0,t.X5]
  push_cast
  linarith only [h k r u (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)]

theorem matching_rows (a : ExtraView v t i s l p q) (b : View t j d f g)
    (h : MatchSide s l t.n t.sum d.c) (c : IncidentSide s l t.n t.sum t.z t.u p q d.c)
    (ps : List (ℕ × ℕ)) (qs : List (ℕ × ℕ × ℕ)) :
    ∀ z ∈ matchingRows i j ps qs, 0 ≤ z.eval v := by
  simp only [matchingRows,List.forall_mem_append,List.forall_mem_singleton]
  refine ⟨⟨a.capacity_row h.limit,?_⟩,?_⟩
  · intro z hz
    obtain ⟨⟨k,r⟩,_,rfl⟩ := List.mem_map.mp hz
    exact a.pair_row b h k r
  intro z hz
  obtain ⟨⟨k,r,u⟩,_,rfl⟩ := List.mem_map.mp hz
  exact a.local_row b c k r u

end Erdos917.Accounts.ExtraView