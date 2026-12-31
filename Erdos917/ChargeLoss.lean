import Erdos917.ChargeIncome
import Erdos917.ChargeScale

/-!
# The total loss from discarded vertices and the compensation on surviving vertices
-/

namespace Erdos917.Charge
open Finset SimpleGraph
open scoped Classical

noncomputable section

variable {V I : Type*} [Fintype V] {F : Network V I} {d : Rates} {i : I}
    {X Y U : Finset V} {x y z : V} {w g : V → ℝ} {a q τ : ℝ}
    {p : V → ℝ} {r : V → Prop} {f : V → Bool}

open Draw

def tossed (Y : Finset V) (w : V → ℝ) (r : V → Prop) : ℝ :=
  ∑ y ∈ Y, if r y then 0 else w y

def Network.over (F : Network V I) (X Y : Finset V) (w p : V → ℝ) : ℝ :=
  ∑ y ∈ Y, if 1/2 < F.expose X p y then w y else 0

theorem safe_loss (ha : 0 < a) (d : Rates) (hp : Legal p) (hw : 0 ≤ w y)
    (hy : y ∉ X) (ok : F.safe X p r y) :
    utility a d.b (w y) - avg p (fun f => utility a d.b (F.renew X p r w f y)) ≤
      2/d.b*(w y * F.expose X p y) := by
  simp only [Network.renew,if_neg hy,if_pos ok,skip_utility]
  rw [avg_smul,no_mark,mul_comm (utility _ _ _)]
  have h := utility_restore ha d.length hw (safe_stay hp ok) (hp.stay_le _)
  have fee := mul_le_mul_of_nonneg_left (hp.loss (F.near X y))
    (mul_nonneg (show 0 ≤ 2/(d.b:ℝ) by positivity) hw)
  unfold Network.expose
  linarith only [h,fee]

theorem away_loss (ha : 0 < a) (d : Rates) (hp : Legal p) (hw : 0 ≤ w y)
    (hy : y ∉ X) (F : Network V I) (r : V → Prop) :
    utility a d.b (w y) - avg p (fun f => utility a d.b (F.renew X p r w f y)) ≤
      (if r y then 0 else w y) + (if 1/2 < F.expose X p y then w y else 0) +
      2/d.b*(w y * F.expose X p y) := by
  have hn := expose_nonneg F X (fun v => (hp v).1) y
  have nn : 0 ≤ 2/d.b*(w y * F.expose X p y) := by positivity
  by_cases ok : F.safe X p r y
  · rw [if_pos ok.1,if_neg (not_lt.mpr ok.2),zero_add,zero_add]
    exact safe_loss ha d hp hw hy ok
  simp only [Network.renew,if_neg hy,if_neg ok,utility_zero,avg_const,sub_zero]
  apply (utility_upper ha d.length hw).trans
  by_cases e : r y
  · rw [if_pos e,if_pos (show 1/2 < F.expose X p y from
      lt_of_not_ge (fun k => ok ⟨e,k⟩))]
    linarith only [nn]
  rw [if_neg e]
  split <;> linarith only [hw,nn]

theorem loss_sum (ha : 0 < a) (d : Rates) (hp : Legal p)
    (hw : ∀ y, 0 ≤ w y) (F : Network V I) (i : I) (r : V → Prop) :
    let X := F.part i
    let Y := F.away i
    ∑ y ∈ Y, (utility a d.b (w y)-avg p (fun f => utility a d.b (F.renew X p r w f y))) ≤
      tossed Y w r + F.over X Y w p + 2/d.b * F.hits X Y p w := by
  intro X Y
  have ne (y) (hy : y ∈ Y) : y ∉ X := fun e => in_away.mp hy (in_part.mp e)
  have h := sum_le_sum (s:=Y) (fun y hy => away_loss ha d hp (hw y) (ne y hy) F r)
  simp only [sum_add_distrib,← mul_sum] at h
  exact h

omit [Fintype V] in
theorem hits_scale (F : Network V I) (X Y : Finset V) (w g : V → ℝ) (τ : ℝ) :
    F.hits X Y (pulse τ g) w = τ*F.hits X Y g w := by
  simp only [Network.hits,exposure_scale,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

omit [Fintype V] in
theorem Trial.scale (h : Trial w g) (hw : ∀ y, 0 ≤ w y)
    (F : Network V I) (X Y : Finset V) (d : Rates) :
    ∃ τ : ℝ, 0 < τ ∧ τ ≤ 1/256 ∧ 1 ≤ τ*Real.exp (2*d.b) ∧
      (d.b:ℝ)*F.over X Y w (pulse τ g) ≤ 4*τ*F.hits X Y g w := by
  obtain ⟨t,a,b,c,m⟩ := choose_scale (Y:=Y) (fun y _ => hw y)
    (fun y _ => expose_nonneg F X h.non y) d
  refine ⟨t,a,b,c,?_⟩
  simp only [Network.over,exposure_scale]
  exact m

end

end Erdos917.Charge
