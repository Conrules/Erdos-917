import Erdos917.Touch
import Erdos917.Additive

/-!
# Missing pairs charged to one shore

The shifted penalty is zero on every shore with at most two
vertices. This permits a uniform estimate for all triangles.
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] (F : SimpleGraph V) (a b c : V)

noncomputable def threshold : ℝ :=
  max 0 (2 * ((shore F a b c).card : ℝ) - cost F 4 a)

theorem threshold_nonneg : 0 ≤ threshold F a b c := le_max_left _ _

theorem threshold_swap : threshold F a b c = threshold F a c b := by
  unfold threshold
  rw [shore_swap F a b c]

theorem threshold_upper :
    threshold F a b c ≤ ((2 * (shore F a b c).card - lack F a : ℕ) : ℝ) := by
  have h : 2 * ((shore F a b c).card : ℝ) ≤
      ((2 * (shore F a b c).card - lack F a : ℕ) : ℝ) + lack F a := by
    norm_cast
    omega
  exact max_le (Nat.cast_nonneg _) (by unfold cost; linarith only [h])

theorem threshold_square :
    (threshold F a b c)^2 + 4 * ((shore F a b c).card : ℝ) * cost F 4 a ≤
      4 * ((shore F a b c).card : ℝ)^2 + (cost F 4 a)^2 := by
  unfold threshold
  rcases le_total (2 * ((shore F a b c).card : ℝ) - cost F 4 a) 0 with h | h
  · rw [max_eq_left h]
    linarith only [sq_nonneg (2 * ((shore F a b c).card : ℝ) - cost F 4 a)]
  rw [max_eq_right h]
  exact le_of_eq (by ring)

noncomputable def thresholds : ℝ :=
  threshold F a b c + threshold F b a c + threshold F c a b

theorem thresholds_rotate : thresholds F b c a = thresholds F a b c := by
  unfold thresholds
  rw [threshold_swap F b c a,threshold_swap F c b a]
  ring

variable {F a b c} {G : SimpleGraph V}

theorem AnchorTriple.charge_common (t : AnchorTriple F a b c) (crit : EdgeCritical G 5)
    (nar : Narrow G F) (le : F ≤ G) :
    threshold F a b c * (common3 F a b c).card ≤
      2 * (holes F (shore F a b c) (common3 F a b c) : ℝ) := by
  let A := shore F a b c
  let T := touching F a b c
  let U := common3 F a b c
  have eq : holes F (A \ T) U = (A \ T).card * U.card := by
    apply holes_full
    intro y hy z hz yz
    exact (mem_sdiff.mp hy).2 (mem_filter.mpr ⟨(mem_sdiff.mp hy).1,z,hz,yz⟩)
  have pay : (A \ T).card * U.card ≤ holes F A U :=
    eq.symm.le.trans (holes_mono le_rfl sdiff_subset (Subset.refl U))
  have cnt := card_sdiff_add_card_eq_card (show T ⊆ A from filter_subset _ _)
  have bound : 2 * T.card ≤ lack F a + 4 := t.touch_bound crit nar le
  have size : 2 * (A.card : ℝ) ≤ 2 * ((A \ T).card : ℝ) + ((lack F a : ℝ) + 4) := by
    norm_cast
    omega
  have upper : threshold F a b c ≤ 2 * ((A \ T).card : ℝ) := by
    change max 0 (2 * (A.card : ℝ) - ((lack F a : ℝ) + 4)) ≤ _
    exact max_le (by positivity) (by linarith only [size])
  refine (mul_le_mul_of_nonneg_right upper (Nat.cast_nonneg U.card)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast pay) (by norm_num)

theorem AnchorTriple.charge_opposite (t : AnchorTriple F a b c) (crit : EdgeCritical G 5)
    (nar : Narrow G F) (le : F ≤ G) :
    threshold F a b c * threshold F b a c ≤
      4 * (holes F (shore F a b c) (shore F b a c) : ℝ) := by
  by_cases big : 3 ≤ (shore F b a c).card
  · have pay := (shore_anchors t.ab t.ac t.bc).four_holes crit le nar
      (fun _ hx => ((mem_shore F).mp hx).2.1) (fun _ hy => ((mem_shore F).mp hy).2.1) big
    have relax : holes G (shore F a b c) (shore F b a c) ≤
        holes F (shore F a b c) (shore F b a c) :=
      holes_mono le (Subset.refl _) (Subset.refl _)
    have q := pay.trans (Nat.mul_le_mul_left 4 relax)
    exact (mul_le_mul (threshold_upper F _ _ _) (threshold_upper F _ _ _)
      (threshold_nonneg F _ _ _) (Nat.cast_nonneg _)).trans (by exact_mod_cast q)
  have small : 2 * ((shore F b a c).card : ℝ) ≤ 4 := by norm_cast; omega
  have zero : threshold F b a c = 0 := by
    unfold threshold cost
    exact max_eq_left (by linarith only [small,Nat.cast_nonneg (α := ℝ) (lack F b)])
  rw [zero,mul_zero]
  positivity

end Erdos917
