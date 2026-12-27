import Erdos917.RootedMutual

/-!
# A product count with independent exceptional sets on the incident edges
-/

namespace Erdos917.Rooted
open Finset SimpleGraph EdgeRows
open scoped Classical

variable {V : Type*} {G F : SimpleGraph V} {H : Finset V} {L : V → Finset V}
  {v : V} {w d : ℝ} {t : ℕ}

noncomputable def light (G : SimpleGraph V) (L : V → Finset V) (w : ℝ) (a y : V) : ℝ :=
  if scale G (L y)*scale G (L a) ≤ w then 1 else 0

theorem light_cover (G F : SimpleGraph V) (H : Finset V)
    (L : V → Finset V) (w : ℝ) {a y : V} (hy : y ∈ within F H a) :
    light G L w a y ≤
      (if y ∈ low G (bilateral F L) H w a then (1:ℝ) else 0) + omitted L a y + omitted L y a := by
  by_cases good : scale G (L y)*scale G (L a) ≤ w
  · rw [light,if_pos good]
    by_cases p : y ∈ L a
    · by_cases q : a ∈ L y
      · have mem : y ∈ low G (bilateral F L) H w a := by
          obtain ⟨yh,ay⟩ := mem_within.mp hy
          exact mem_low.mpr ⟨yh,⟨ay,p,q⟩,
            le_trans (mul_le_mul (scale_mono G (within_bilateral F H L y))
              (scale_mono G (within_bilateral F H L a)) (scale_pos _ _).le
                (scale_pos _ _).le) good⟩
        simp [mem,omitted,p,q]
      simp only [omitted,if_pos q]
      split_ifs <;> norm_num
    simp only [omitted,if_pos p]
    split_ifs <;> norm_num
  rw [light,if_neg good]
  unfold omitted
  split_ifs <;> norm_num

theorem light_total (G F : SimpleGraph V) (H : Finset V)
    (L : V → Finset V) (w : ℝ) :
    pairSum F H (light G L w) ≤
      (∑ a ∈ H, ((low G (bilateral F L) H w a).card : ℝ)) + 2*pairSum F H (omitted L) := by
  have piece (a : V) (_ : a ∈ H) :
      (∑ y ∈ within F H a, light G L w a y) ≤
        ((low G (bilateral F L) H w a).card : ℝ) +
        (∑ y ∈ within F H a, omitted L a y) + ∑ y ∈ within F H a, omitted L y a := by
    have b := sum_le_sum (s:=within F H a) fun _ hy => light_cover G F H L w hy
    rw [sum_add_distrib,sum_add_distrib,sum_boole] at b
    have sub : low G (bilateral F L) H w a ⊆ within F H a := by
      intro y hy
      obtain ⟨s,p,_⟩ := mem_low.mp hy
      exact mem_within.mpr ⟨s,p.1⟩
    have eq : (within F H a).filter (fun y => y ∈ low G (bilateral F L) H w a) =
        low G (bilateral F L) H w a := by
      ext y
      rw [mem_filter]
      exact and_iff_right_of_imp fun h => sub h
    rwa [eq] at b
  have all := sum_le_sum piece
  rw [sum_add_distrib,sum_add_distrib] at all
  have rev := pairSum_rev F H (omitted L)
  unfold pairSum at *
  linarith only [all,rev]

theorem light_bound [Fintype V] (crit : EdgeCritical G 5) (le : F ≤ G)
    (sub : H ⊆ outNbr G v) (hw : 0 ≤ w) (hd : 0 < d)
    (fit : w*(H.card : ℝ)^2 ≤ d^3) (h : ∀ a ∈ H, Trimmed (within F H a) (L a) t) :
    pairSum F H (light G L w) ≤ (d+2*t)*H.card := by
  have cap := low_bound crit ((bilateral_le F L).trans le) sub hw hd fit
  linarith only [cap,light_total G F H L w,omitted_cost h]

end Erdos917.Rooted
