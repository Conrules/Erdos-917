import Erdos917.VariableExterior

/-!
# The combined deficit of three exterior rectangles

For each shore the first loss is the shortfall of the reached set
from its allowed size. The second loss counts services in excess
of the private neighbors required outside the cover, with the
same four-unit shift as in the missing degree. Both sums are
bounded at the very same common neighbor.
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {a b c z : V}
    {m i q : ℕ}

noncomputable def reachLoss (G F : SimpleGraph V) (a b c : V) (q : ℕ) : ℝ :=
  (shore F a b c).card - (q : ℝ) - (reached G F a b c).card

noncomputable def serviceLoss (G F : SimpleGraph V) (a b c : V) (m : ℕ) : ℝ :=
  (service G F a b c).card + 4 + (m : ℝ) - (reached G F a b c).card

theorem serviceLoss_eq (G F : SimpleGraph V) (a b c : V) (m : ℕ) :
    cost F 4 a - (shore F a b c).card - serviceLoss G F a b c m =
      (reached G F a b c).card + ((idle G F a b c).card : ℝ) - m := by
  have cnt : ((idle G F a b c).card : ℝ) + (service G F a b c).card +
      (shore F a b c).card = lack F a := by exact_mod_cast idle_count G F a b c
  unfold serviceLoss cost
  linarith only [cnt]

theorem ShoreData.loss_nonneg (h : ShoreData G F a (shore F a b c) m i q)
    (t : AnchorTriple F a b c) (crit : EdgeCritical G 5) (nar : Narrow G F) (le : F ≤ G) :
    0 ≤ reachLoss G F a b c q ∧ 0 ≤ serviceLoss G F a b c m := by
  obtain ⟨first,second⟩ := h.hit_bound t crit nar le
  have p : ((reached G F a b c).card : ℝ) ≤ m + ((service G F a b c).card : ℝ) + 2 :=
    by exact_mod_cast first
  have f : ((reached G F a b c).card : ℝ) + q ≤ (shore F a b c).card :=
    by exact_mod_cast second
  unfold reachLoss serviceLoss
  constructor <;> linarith only [p,f]

theorem AnchorTriple.loss_totals (t : AnchorTriple F a b c)
    (crit : EdgeCritical G 5) (pair : Coupled G F) (le : F ≤ G)
    (m₁ q₁ m₂ q₂ m₃ q₃ : ℕ) (hz : z ∈ common3 F a b c) :
    2*((common3 F a b c).card : ℝ) + (q₁+q₂+q₃ : ℝ) +
      (reachLoss G F a b c q₁ + reachLoss G F b c a q₂ + reachLoss G F c a b q₃) ≤
      cost F 4 z ∧
    (Fintype.card V + 2 : ℝ) -
      2*(cost F 4 a+cost F 4 b+cost F 4 c+(common3 F a b c).card-(Fintype.card V + 2 : ℝ)) -
      (m₁+m₂+m₃ : ℝ) + (common3 F a b c).card +
      (serviceLoss G F a b c m₁ + serviceLoss G F b c a m₂ + serviceLoss G F c a b m₃) ≤
      cost F 4 z := by
  have count := t.contact_cost crit pair.narrow le hz
  have n := out_lack F z
  have s := ContactCount.sum_services t crit pair le
  have p := ContactCount.sum_inactive t crit pair.narrow le
  constructor
  · have raw : (shore F a b c).card + (shore F b c a).card + (shore F c a b).card +
        2 * (common3 F a b c).card ≤ lack F z + 4 +
        (reached G F a b c).card + (reached G F b c a).card + (reached G F c a b).card := by omega
    have cast : ((shore F a b c).card : ℝ) + (shore F b c a).card + (shore F c a b).card +
        2 * (common3 F a b c).card ≤ (lack F z : ℝ) + 4 +
        (reached G F a b c).card + (reached G F b c a).card + (reached G F c a b).card :=
      by exact_mod_cast raw
    unfold cost reachLoss
    linarith only [cast]
  have raw : 3 * Fintype.card V + (common3 F a b c).card +
      (service G F a b c).card + (service G F b c a).card + (service G F c a b).card ≤
      2*(lack F a + lack F b + lack F c + (common3 F a b c).card) +
      lack F z + (reached G F a b c).card + (reached G F b c a).card +
      (reached G F c a b).card + 10 := by omega
  have cast : 3 * (Fintype.card V : ℝ) + (common3 F a b c).card +
      (service G F a b c).card + (service G F b c a).card + (service G F c a b).card ≤
      2*(lack F a + lack F b + lack F c + (common3 F a b c).card : ℝ) +
      lack F z + (reached G F a b c).card + (reached G F b c a).card +
      (reached G F c a b).card + 10 := by exact_mod_cast raw
  unfold cost serviceLoss
  linarith only [cast]

end Erdos917
