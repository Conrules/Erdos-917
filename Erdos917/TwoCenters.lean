import Erdos917.ChargedNeighbors

/-!
# A degree requirement gives a total cost bound
-/

namespace Erdos917.Demand
open Finset SimpleGraph
open scoped Classical

variable {V : Type*} {F : SimpleGraph V} {W H : Finset V} {c : V → ℝ}
    {r t : ℝ}

theorem Priced.estimate (a : Priced F c W H r t) (hr : 0 ≤ r) :
    ∃ u v : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ u+v ≤ r ∧
      (H.card : ℝ)*(r-u-v)+(t-r+u)*u+(t-r+v)*v ≤ ∑ z ∈ W, c z := by
  by_cases full : ∀ z ∈ H, r ≤ c z
  · refine ⟨0,0,le_rfl,le_rfl,by linarith only [hr],?_⟩
    have lb : ∀ z ∈ W, (if z ∈ H then r else 0) ≤ c z := by
      intro z hz
      split
      · exact full _ ‹z ∈ H›
      · exact a.non _ hz
    have hs := sum_le_sum lb
    rw [sum_members a.sub] at hs
    simpa using hs
  push Not at full
  obtain ⟨x,hx,lt⟩ := full
  obtain ⟨p,hp,low⟩ := exists_min_image H c ⟨x,hx⟩
  have pr := (low x hx).trans lt.le
  have paid := mul_le_mul_of_nonneg_right (a.degree p hp) (sub_nonneg.mpr pr)
  by_cases wide : ∀ z ∈ H, F.Adj p z → r ≤ c z
  · refine ⟨r-c p,0,sub_nonneg.mpr pr,le_rfl,by linarith only [a.non p (a.sub hp)],?_⟩
    have raw := sum_le_sum (a.one_row hp low wide)
    rw [sum_add_distrib,sum_members a.sub,sum_flag] at raw
    linarith only [raw,paid]
  push Not at wide
  obtain ⟨y,hy,py,ly⟩ := wide
  obtain ⟨q,hq,mq⟩ := exists_min_image (H.filter (F.Adj p)) c
    ⟨y,mem_filter.mpr ⟨hy,py⟩⟩
  have qr := (mq y (mem_filter.mpr ⟨hy,py⟩)).trans ly.le
  obtain ⟨hq,pq⟩ := mem_filter.mp hq
  have paid' := mul_le_mul_of_nonneg_right (a.degree q hq) (sub_nonneg.mpr qr)
  refine ⟨r-c p,r-c q,sub_nonneg.mpr pr,sub_nonneg.mpr qr,
    by linarith only [a.edge p (a.sub hp) q (a.sub hq) pq],?_⟩
  have raw := sum_le_sum (a.pair_row hp hq pq low
    (fun z hz ez => mq z (mem_filter.mpr ⟨hz,ez⟩)) pr qr)
  rw [sum_add_distrib,sum_add_distrib,sum_members a.sub,sum_flag,sum_flag] at raw
  linarith only [raw,paid,paid']

theorem Priced.bound (a : Priced F c W H r t) (hr : 0 ≤ r)
    {h w : ℝ} (keep : h ≤ H.card) (slack : h + w ≤ t) :
    2*r*h ≤ 2*(∑ z ∈ W, c z) + (r-w)^2 := by
  obtain ⟨u,v,hu,hv,uv,raw⟩ := a.estimate hr
  have cap : 0 ≤ r-u-v := by linarith only [uv]
  linarith only [raw,mul_le_mul_of_nonneg_right keep cap,
    mul_le_mul_of_nonneg_right slack (add_nonneg hu hv),
    sq_nonneg (2*u+w-r),sq_nonneg (2*v+w-r)]

end Erdos917.Demand
