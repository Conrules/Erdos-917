import Erdos917.InsideShore

/-!
# Quadratic constraints from the least expensive matching edge
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

open Accounts

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {a b c : V} {A : Finset V}
    {m i q : ℕ} {P r t u h d k : ℝ} {e : V → ℝ}


theorem ShoreData.inside_price (s : ShoreData G F a (shore F a b c) m i q)
    (p : AnchorTriple F a b c) (crit : EdgeCritical G 5)
    (pair : Coupled G F) (le : F ≤ G)
    (cap : CenterLimit G F P)
    (pay : PairWeights G F (shore F a b c) e (pairPrice F a b c) d)
    (high : ∀ x ∈ shore F a b c, cost F 4 x-cost F 4 a ≤ e x)
    (price : u ≤ 0.2*(Fintype.card V + 2 : ℝ)+P+
      (shore F a b c).card-2*cost F 4 a-pairPrice F a b c)
    (hk : 1 ≤ k) (neg : pairPrice F a b c < 0 → 2 ≤ k)
    (low : r ≤ d-pairPrice F a b c) (size : h*k ≤ m) (hn : 0 ≤ h) (ht : 0 ≤ t) :
    let L := (∑ z ∈ shore F a b c, e z)-m*pairPrice F a b c
    0 ≤ 4*t*(1+t)*L+(h+t*(r-u))^2-4*t*h*r := by
  intro L
  rcases Nat.eq_zero_or_pos m with zero|pos
  · have hz : h = 0 := by
      rw [zero,Nat.cast_zero] at size
      exact le_antisymm (le_trans (le_mul_of_one_le_right hn hk) size) hn
    have paid : 0 ≤ L := by
      unfold L
      rw [zero,Nat.cast_zero,zero_mul,sub_zero]
      exact sum_nonneg pay.nonneg
    rw [hz,mul_zero,zero_mul,sub_zero]
    positivity
  obtain ⟨_,col⟩ := (shore_anchors p.ab p.ac p.bc).binary crit le pair.narrow
  obtain ⟨I,f,mat,eq⟩ := s.positive_matching pos col
  have res := pay.inside_square mat cap high price hk neg low
    (by rw [eq]; exact size : h*k ≤ ((shore F a b c \ I).card : ℝ)) hn ht
  dsimp only at res
  rw [eq] at res
  exact res

theorem ShoreData.inside_plain (s : ShoreData G F a (shore F a b c) m i q)
    (p : AnchorTriple F a b c) (crit : EdgeCritical G 5)
    (pair : Coupled G F) (le : F ≤ G)
    (minimum : ∀ x ∈ shore F a b c, cost F 4 a ≤ cost F 4 x)
    (cap : CenterLimit G F P)
    (price : u ≤ 0.2*(Fintype.card V + 2 : ℝ)+P+
      (shore F a b c).card-2*cost F 4 a-pairPrice F a b c)
    (hk : 1 ≤ k) (neg : pairPrice F a b c < 0 → 2 ≤ k)
    (size : h*k ≤ m) (hn : 0 ≤ h) (ht : 0 ≤ t) :
    let w := pairPrice F a b c
    let L := extraCost F (shore F a b c) (cost F 4 a)-m*w
    let x := pairGain F b c - w
    0 ≤ 4*t*(1+t)*L+(h+t*(x-u))^2-4*t*h*x :=
  s.inside_price p crit pair le cap (p.pair_weights crit pair le minimum)
    (fun _ _ => le_rfl) price hk neg le_rfl size hn ht

theorem ShoreData.inside_local (s : ShoreData G F a (shore F a b c) m i q)
    (p : AnchorTriple F a b c) (crit : EdgeCritical G 5)
    (pair : Coupled G F) (le : F ≤ G)
    (minimum : ∀ x ∈ shore F a b c, cost F 4 a ≤ cost F 4 x)
    (cap : CenterLimit G F P)
    (price : u ≤ 0.2*(Fintype.card V + 2 : ℝ)+P+
      (shore F a b c).card-2*cost F 4 a-pairPrice F a b c)
    (hk : 1 ≤ k) (neg : pairPrice F a b c < 0 → 2 ≤ k)
    (size : h*k ≤ m) (hn : 0 ≤ h) (ht : 0 ≤ t) :
    let A := shore F a b c
    let w := pairPrice F a b c
    let L := extraCost F A (cost F 4 a)-m*w
    let M := (holes F A (singleView F a b c) : ℝ)
    let x := localGain F a b c - w
    0 ≤ 4*t*(1+t)*(L+2/7*M)+(h+t*(x-u))^2-4*t*h*x := by
  intro A w L M x
  have raw := s.inside_price p crit pair le cap (p.local_weights crit pair le minimum)
    (fun _ _ => le_add_of_nonneg_right (by positivity)) price hk neg le_rfl size hn ht
  dsimp only at raw
  rw [local_total] at raw
  unfold x L M w A
  linarith only [raw]

end Erdos917
