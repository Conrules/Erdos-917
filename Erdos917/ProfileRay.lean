import Erdos917.ProfileChord

/-!
# A truncated affine test with a second contribution above a threshold
-/

namespace Erdos917.Profile
open Finset
open scoped Classical

variable {l x r : ℝ}

theorem chord_const_mul {a : ℝ} (l x r : ℝ) :
    Chord l x r (fun t => a*t) := by
  unfold Chord
  exact le_of_eq (by ring)

theorem chord_center {A B c : ℝ} (pb : 0 ≤ B) (pc : 0 ≤ c)
    (ll : l ≤ x) (rr : x ≤ r) (br : A/B ≤ l ∨ r ≤ A/B) :
    Chord l x r (fun u => c*(1+u)*max (A-B*u) 0) := by
  by_cases bp : B = 0
  · simp only [Chord,bp,zero_mul,sub_zero]
    exact le_of_eq (by ring)
  have pos : 0 < B := lt_of_le_of_ne pb (Ne.symm bp)
  rcases br with lo|hi
  · have ne {u : ℝ} (hu : l ≤ u) : max (A-B*u) 0 = 0 := by
      apply max_eq_right
      exact sub_nonpos.mpr ((div_le_iff₀' pos).mp (lo.trans hu))
    simp only [Chord,ne (le_refl l),ne (ll.trans rr),ne ll,mul_zero,add_zero,le_refl]
  · have eq {u : ℝ} (hu : u ≤ r) : max (A-B*u) 0 = A-B*u :=
      max_eq_left (sub_nonneg.mpr ((le_div_iff₀' pos).mp (hu.trans hi)))
    simp only [Chord,eq (ll.trans rr),eq (le_refl r),eq rr]
    have d : 0 ≤ c*B*(r-l)*(x-l)*(r-x) :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg pc pb)
        (sub_nonneg.mpr (ll.trans rr))) (sub_nonneg.mpr ll)) (sub_nonneg.mpr rr)
    linarith only [d]

theorem chord_gate {A B d k e : ℝ} (pb : 0 ≤ B) (pd : 0 ≤ d)
    (pk : 0 ≤ k) (pe : 0 ≤ e)
    (ll : l ≤ x) (rr : x ≤ r)
    (br : A/B ≤ l ∨ r ≤ A/B) (gate : d/k ≤ l ∨ r ≤ d/k) :
    Chord l x r (fun u => if d < k*u then e*max (A-B*u) 0 else 0) := by
  by_cases kp : k = 0
  · simp [Chord,kp,pd.not_gt]
  have pos : 0 < k := lt_of_le_of_ne pk (Ne.symm kp)
  rcases gate with lo|hi
  · by_cases xx : l = x
    · subst l
      simp [Chord]
    have dx : d < k*x := (div_lt_iff₀' pos).mp
      (lt_of_le_of_lt lo (lt_of_le_of_ne ll xx))
    have dr := dx.trans_le (mul_le_mul_of_nonneg_left rr pk)
    have hl : (if d < k*l then e*max (A-B*l) 0 else 0) ≤ e*max (A-B*l) 0 := by
      split
      · exact le_rfl
      · exact mul_nonneg pe (le_max_right _ _)
    simp only [Chord, if_pos dx, if_pos dr]
    apply (add_le_add_left (mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr rr)) _).trans
    by_cases bp : B = 0
    · simp only [bp,zero_mul,sub_zero]
      exact le_of_eq (by ring)
    have b : 0 < B := lt_of_le_of_ne pb (Ne.symm bp)
    rcases br with bl|bh
    · have ne {u : ℝ} (hu : l ≤ u) : max (A-B*u) 0 = 0 :=
        max_eq_right (sub_nonpos.mpr ((div_le_iff₀' b).mp (bl.trans hu)))
      simp [ne (le_refl l),ne (ll.trans rr),ne ll]
    · have eq {u : ℝ} (hu : u ≤ r) : max (A-B*u) 0 = A-B*u :=
        max_eq_left (sub_nonneg.mpr ((le_div_iff₀' b).mp (hu.trans bh)))
      rw [eq (ll.trans rr),eq (le_refl r),eq rr]
      exact le_of_eq (by ring)
  · have ne {u : ℝ} (hu : u ≤ r) : ¬d < k*u :=
      ((le_div_iff₀' pos).mp (hu.trans hi)).not_gt
    simp [Chord,ne (ll.trans rr),ne (le_refl r),ne rr]

end Erdos917.Profile
