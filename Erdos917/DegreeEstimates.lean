import Erdos917.UnmatchedCharge

/-!
# Two families of quadratic shore constraints

The first family uses the entire independent set in the private
observer count. The second reserves the marked-edge contribution
of the matching and uses only unmatched observers.
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {a b c x : V}
    {A I : Finset V} {m i q : ℕ} {r : ℝ}

theorem ShoreData.remaining (s : ShoreData G F a (shore F a b c) m i q)
    (t : AnchorTriple F a b c) (crit : EdgeCritical G 5) (pair : Coupled G F) (le : F ≤ G)
    (minimum : ∀ z ∈ shore F a b c, cost F 4 a ≤ cost F 4 z) :
    0 ≤ extraCost F (shore F a b c) (cost F 4 a) - m * pairPrice F a b c :=
  sub_nonneg.mpr (s.marked t crit pair le minimum)

theorem ShoreData.unmatched_cover (s : ShoreData G F a (shore F a b c) m i q)
    (t : AnchorTriple F a b c) (crit : EdgeCritical G 5) (pair : Coupled G F) (le : F ≤ G)
    (minimum : ∀ z ∈ shore F a b c, cost F 4 a ≤ cost F 4 z)
    (big : 3 ≤ (shore F a b c).card) (slope : 0 ≤ r) :
    2*r * internalArcs F (shore F a b c) ≤
    2*r*m*(2*(m : ℝ) + (cost F 4 a - (shore F a b c).card)) +
      (r^2*m^2 + (cost F 4 a - (shore F a b c).card)^2 +
      4*(extraCost F (shore F a b c) (cost F 4 a) - m * pairPrice F a b c)) := by
  obtain ⟨I,hI,size⟩ := s.exactCover big
  obtain ⟨g,binary⟩ := (shore_anchors t.ab t.ac t.bc).binary crit le pair.narrow
  obtain ⟨f,hf⟩ := hI.matching binary
  have rest := s.remaining t crit pair le minimum
  apply collect_cover hI le size (by positivity)
  intro x hx
  exact unmatched_tangent (Nat.cast_nonneg _) slope (neighbor_difference F hI.sub x).1 rest
    (hf.unmatched_charge t crit pair le minimum size (mem_sdiff.mp hx).1)

theorem demand_tangent {J m y q c p H δ B r : ℝ} (hm : 0 ≤ m)
    (slope : 0 ≤ r) (zero : 0 ≤ B) (base : H ≤ δ + J) (joint : H ≤ δ + m * (y+q-m))
    (margin : c-y+m ≤ p) (either : 2*r*J ≤ 2*r*m*p + B ∨ y+q-m ≤ c-y+m) :
    2*r*(H-δ-m*p) ≤ B := by
  rcases either with big | small
  · linarith only [mul_le_mul_of_nonneg_left base (show 0 ≤ 2*r by positivity),big]
  have fit := mul_le_mul_of_nonneg_left (small.trans margin) hm
  exact (mul_nonpos_of_nonneg_of_nonpos (by positivity)
    (show H-δ-m*p ≤ 0 by linarith only [joint,fit])).trans zero

theorem ShoreData.observer_estimate (h : ShoreData G F a (shore F a b c) m i q)
    (t : AnchorTriple F a b c) (crit : EdgeCritical G 5) (pair : Coupled G F) (le : F ≤ G)
    (minimum : ∀ z ∈ shore F a b c, cost F 4 a ≤ cost F 4 z) (slope : 0 ≤ r) :
    2*r*((holes F (shore F a b c) (shore F b a c) : ℝ) +
      holes F (shore F a b c) (shore F c a b) + (common3 F a b c).card * (q : ℝ) +
      ((shore F a b c).card - (q : ℝ)) * ((shore F a b c).card - (q : ℝ) - m) -
      (shore F a b c).card * (cost F 4 a - (shore F a b c).card)
      - extraCost F (shore F a b c) (cost F 4 a)
      - m*(cost F 4 a - (shore F a b c).card + m)) ≤
    r^2*m^2 + (cost F 4 a - (shore F a b c).card + m)^2 +
      4*extraCost F (shore F a b c) (cost F 4 a) := by
  have zero : 0 ≤ extraCost F (shore F a b c) (cost F 4 a) :=
    sum_nonneg fun z hz => sub_nonneg.mpr (minimum z hz)
  refine demand_tangent (Nat.cast_nonneg _) slope (by positivity)
    (h.estimate t crit pair.narrow le) (h.joint_estimate t crit pair.narrow le)
    (le_refl (cost F 4 a - (shore F a b c).card + m)) ?_
  rcases le_or_gt 3 (shore F a b c).card with big | small
  · obtain ⟨I,hI,size⟩ := h.exactCover big
    exact Or.inl (hI.observer_cover t crit pair.narrow le minimum size r)
  exact Or.inr (h.small_joint small (shore_margin F a b c))

theorem ShoreData.unmatched_estimate (h : ShoreData G F a (shore F a b c) m i q)
    (t : AnchorTriple F a b c) (crit : EdgeCritical G 5) (pair : Coupled G F) (le : F ≤ G)
    (minimum : ∀ z ∈ shore F a b c, cost F 4 a ≤ cost F 4 z) (slope : 0 ≤ r) :
    2*r*((holes F (shore F a b c) (shore F b a c) : ℝ) +
      holes F (shore F a b c) (shore F c a b) + (common3 F a b c).card * (q : ℝ) +
      ((shore F a b c).card - (q : ℝ)) * ((shore F a b c).card - (q : ℝ) - m) -
      (shore F a b c).card * (cost F 4 a - (shore F a b c).card)
      - extraCost F (shore F a b c) (cost F 4 a)
      - m*(2*(m : ℝ) + (cost F 4 a - (shore F a b c).card))) ≤
    r^2*m^2 + (cost F 4 a - (shore F a b c).card)^2 +
      4*(extraCost F (shore F a b c) (cost F 4 a) - m * pairPrice F a b c) := by
  have rest := h.remaining t crit pair le minimum
  have fit : cost F 4 a - (shore F a b c).card + m ≤
      2*(m : ℝ) + (cost F 4 a - (shore F a b c).card) := by
    linarith only [Nat.cast_nonneg (α := ℝ) m]
  refine demand_tangent (Nat.cast_nonneg _) slope (by positivity)
    (h.estimate t crit pair.narrow le) (h.joint_estimate t crit pair.narrow le) fit ?_
  rcases le_or_gt 3 (shore F a b c).card with big | small
  · exact Or.inl (h.unmatched_cover t crit pair le minimum big slope)
  exact Or.inr (h.small_joint small (shore_margin F a b c))

end Erdos917
