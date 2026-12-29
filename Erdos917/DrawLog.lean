import Erdos917.DrawThreshold
import Erdos917.DrawVolume

/-!
# An explicit double-logarithmic selection window
-/

namespace Erdos917.Draw
open Finset SimpleGraph
open scoped Classical

open Real

variable {d n u m k : ℝ} {t : ℕ}


noncomputable def rate (d : ℝ) := min 1 (d^2/512)

theorem rate_pos (hd : 0 < d) : 0 < rate d := by unfold rate; positivity

theorem log_window (dp : 0 < d) (np : 0 < n) (mp : 0 < m)
    (u1 : 20 ≤ sqrt (log n)) (big : 10*|log (d^2)| ≤ sqrt (log n))
    (large : 122880/d^8 ≤ log n)
    (size : m^2 ≤ rate d*n*log (log n)) :
    Window n d m m (log (log n)/8) ⌈4*sqrt (log n)⌉₊ := by
  let u := sqrt (log n)
  have logp : 0 < log n := lt_of_lt_of_le (by positivity) large
  have eq : u^2 = log n := sq_sqrt logp.le
  have lg : 1 < log n := by rw [← eq]; change 20 ≤ u at u1; nlinarith
  have cp := log_pos lg
  have ex : exp (u^2) = n := by rw [eq,exp_log np]
  have E : exp (4*(log (log n)/8)) = u := by
    rw [show 4*(log (log n)/8) = log (log n)/2 by ring,exp_half,exp_log logp]
  have mv : m^2 ≤ n*u^2 := by
    rw [eq]
    apply size.trans
    exact mul_le_mul (mul_le_of_le_one_left np.le (show rate d ≤ 1 from min_le_left _ _))
      (log_le_self logp.le) cp.le np.le
  refine ⟨dp,mp,by positivity,?_,?_,?_,?_⟩
  · rw [E]
    exact Nat.le_ceil _
  · exact bulk dp np ex u1 big (Nat.ceil_lt_add_one (by positivity)).le mv
  · have b := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (min_le_right 1 (d^2/512)) np.le) cp.le
    unfold rate at size
    linarith only [size,b]
  rw [E]
  exact wide dp np ex (by rwa [eq]) mv mv

open Filter

theorem eventually_window (dp : 0 < d) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℝ, 0 < m → m^2 ≤ rate d*n*log (log n) →
      ∃ C t, Window n d m m C t := by
  have a : Tendsto (fun n : ℕ => log (n:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have b : Tendsto (fun n : ℕ => sqrt (log (n:ℝ))) atTop atTop := tendsto_sqrt_atTop.comp a
  filter_upwards [eventually_gt_atTop 0,b.eventually (eventually_ge_atTop 20),
    b.eventually (eventually_ge_atTop (10*|log (d^2)|)),
    a.eventually (eventually_ge_atTop (122880/d^8))] with n np h l v m mp size
  exact ⟨_,_,log_window dp (Nat.cast_pos.mpr np) mp h l v size⟩

end Erdos917.Draw
