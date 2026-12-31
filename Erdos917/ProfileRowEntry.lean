import Erdos917.ProfileRowOpt

/-!
# Summing the guaranteed price over the entries of one row
-/

namespace Erdos917.Profile
open Finset
open scoped Classical

variable {ι : Type*} {A : Finset ι}
  {m t q H b k z s u L X Y p d E B R J α : ℝ}
  {w f g h v : ι → ℝ}

theorem row_shortfall (pq : 0 ≤ q) (ht : 0 ≤ t)
    (hc : 0 ≤ J) (hd : 0 ≤ d) (short : H ≤ t+d+J) :
    rowBase H q t ≤ J*max 0 (q-t)+q*d := by
  have low : max 0 (H-t) ≤ J+d := max_le (by positivity) (by linarith)
  have high : max 0 (q-t) ≤ q := max_le pq (by linarith)
  have h := mul_le_mul_of_nonneg_right low (show 0 ≤ max 0 (q-t) by exact le_max_left _ _)
  have h' := mul_le_mul_of_nonneg_right high hd
  unfold rowBase
  linarith only [h,h']

theorem row_discounts (pos : ∀ x ∈ A, 0 ≤ w x)
    (err : ∀ x ∈ A, 0 ≤ h x) (st : t ≤ s)
    (cap : ∑ x ∈ A, w x ≤ H) (q : ℝ) :
    (∑ x ∈ A, w x)*max 0 (q-t) ≤
      (∑ x ∈ A, w x*max 0 (q-s-h x))+H*(s-t)+(∑ x ∈ A, w x*h x) := by
  have step : ∀ x ∈ A, w x*max 0 (q-t) ≤
      w x*max 0 (q-s-h x)+w x*(s-t)+w x*h x := by
    intro x hx
    have a : max 0 (q-t) ≤ max 0 (q-s-h x)+(s-t)+h x := by
      apply max_le
      · exact add_nonneg (add_nonneg (le_max_left _ _) (sub_nonneg.mpr st)) (err x hx)
      · linarith only [le_max_right (0:ℝ) (q-s-h x)]
    simpa only [mul_add] using mul_le_mul_of_nonneg_left a (pos x hx)
  have v := sum_le_sum step
  rw [←sum_mul,sum_add_distrib,sum_add_distrib,←sum_mul] at v
  exact v.trans (add_le_add_left (add_le_add_right (mul_le_mul_of_nonneg_right cap
    (sub_nonneg.mpr st)) _) _)

theorem entry_lower (pq : 0 ≤ q) (ht : 0 ≤ t) (st : t ≤ s) (hd : 0 ≤ d)
    (pos : ∀ x ∈ A, 0 ≤ w x) (err : ∀ x ∈ A, 0 ≤ h x)
    (cap : ∑ x ∈ A, w x ≤ H) (short : H ≤ t+d+∑ x ∈ A, w x) :
    rowBase H q t ≤
      (∑ x ∈ A, w x*max 0 (q-s-h x))+(H*(s-t)+(∑ x ∈ A, w x*h x)+q*d) := by
  have p := sum_nonneg pos
  have a := row_shortfall pq ht p hd short
  have b := row_discounts pos err st cap q
  linarith only [a,b]

theorem WeightedRowTest.expense (pos : ∀ x ∈ A, 0 ≤ w x) (unit : ∑ x ∈ A, w x = 1)
    (hm : 0 < m) (a : m ≤ H) (l : m ≤ q)
    (pa : 0 ≤ α) (px : 0 ≤ X) (py : 0 ≤ Y) (pz : 0 ≤ z)
    (rows : ∀ x ∈ A, 0 ≤ f x) (mean : ∑ x ∈ A, w x*f x ≤ m)
    (err : ∀ x ∈ A, 0 ≤ h x) (total : ∑ x ∈ A, w x*h x ≤ E)
    (loss : ∀ x ∈ A, rowBase H q (f x) ≤ g x+H*h x)
    (test : WeightedRowTest A w f g α q X Y m 2 z)
    (defL : L = max 0 ((H-m)*(q-m)-2*H*E)) (paid : X+Y ≤ B) :
    4*α*L^2 ≤ m*q*(B+L)^2+4*z*(B+L) := by
  have h₁ := WeightedRowTest.product pos unit (k := 1) (b := 1) (by norm_num)
    hm a l (by norm_num) pa px py pz rows mean err total loss
    (by norm_num; exact test)
  norm_num at h₁
  rw [←defL] at h₁
  have pl : 0 ≤ L := defL ▸ le_max_left _ _
  have pq := hm.trans_le l
  have mono : (X+Y+L)^2 ≤ (B+L)^2 := by gcongr
  have gap := mul_le_mul_of_nonneg_left mono (show 0 ≤ m*q by positivity)
  have diff := mul_nonneg (show 0 ≤ B-Y by linarith) pz
  have sq := mul_nonneg (sq_nonneg (X-(Y+L))) (show 0 ≤ m*q by positivity)
  linarith only [h₁,gap,diff,sq]

end Erdos917.Profile
