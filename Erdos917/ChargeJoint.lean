import Erdos917.ChargeRenew

/-!
# Pairwise estimates for the compensated vertex weights
-/

namespace Erdos917.Charge
open Finset SimpleGraph
open scoped Classical

noncomputable section

variable {V I : Type*} [Fintype V] {F : Network V I} {d : Rates} {i : I}
    {X Y U : Finset V} {x y z : V} {w g : V → ℝ} {a q τ : ℝ}
    {p : V → ℝ} {r : V → Prop} {f : V → Bool}

open Draw

def gate (r : V → Prop) (y : V) : ℝ := if r y then 1 else 0

omit [Fintype V] in
theorem gate_nonneg (r : V → Prop) (y : V) : 0 ≤ gate r y := by
  unfold gate; split <;> norm_num

theorem joint_here (hp : Legal p) (hw : ∀ v, 0 ≤ w v) (hx : x ∈ X)
    (F : Network V I) (r : V → Prop) (y : V) :
    avg p (fun f => F.renew X p r w f x * F.renew X p r w f y) ≤ w x * w y := by
  have h := hp.mono (fun f => mul_le_mul_of_nonneg_right
    (renew_here hx (hw x) F p r f) (renew_range hp (hw y) F X r f).1)
  apply h.trans
  rw [avg_smul]
  exact mul_le_mul_of_nonneg_left (renew_mean hp (hw y) F X r) (hw x)

theorem joint_either (hp : Legal p) (hw : ∀ v, 0 ≤ w v) (h : x ∈ X ∨ y ∈ X)
    (F : Network V I) (r : V → Prop) :
    avg p (fun f => F.renew X p r w f x * F.renew X p r w f y) ≤ w x * w y := by
  rcases h with left|right
  · exact joint_here hp hw left F r y
  simp_rw [mul_comm (F.renew X p r w _ x)]
  rw [mul_comm (w x)]
  exact joint_here hp hw right F r x

theorem joint_safe (hp : Legal p) (hw : ∀ v, 0 ≤ w v)
    (hy : y ∉ X) (hz : z ∉ X) (sy : F.safe X p r y) (sz : F.safe X p r z) :
    avg p (fun f => F.renew X p r w f y * F.renew X p r w f z) ≤ w y*w z +
      4*(w y*w z*(∑ x ∈ F.near X y ∩ F.near X z, p x)) := by
  let S := F.near X y
  let T := F.near X z
  let c := w y / stay p S * (w z / stay p T)
  have left : 1/2 ≤ stay p S := safe_stay hp sy
  have right : 1/2 ≤ stay p T := safe_stay hp sz
  have l : 0 < stay p S := by linarith
  have m : 0 < stay p T := by linarith
  have hy' := hw y
  have hz' := hw z
  have cp : 0 ≤ c := by unfold c; positivity
  have eq : c * (stay p S*stay p T) = w y*w z := by unfold c; field_simp
  have small : c ≤ 4*(w y*w z) := by
    have q : 1/4 ≤ stay p S*stay p T := by linarith only [mul_le_mul left right (show (0:ℝ) ≤ 1/2 by norm_num) l.le]
    linarith only [mul_le_mul_of_nonneg_left q cp,eq]
  have rep (f : V → Bool) : F.renew X p r w f y * F.renew X p r w f z =
      c*(skip S f*skip T f) := by
    simp only [Network.renew,if_neg hy,if_neg hz,if_pos sy,if_pos sz,c,S,T]
    ring
  simp_rw [rep]
  rw [avg_smul,avoid_both]
  have fine := mul_le_mul_of_nonneg_left (hp.joint S T) cp
  have up := mul_le_mul_of_nonneg_right small
    (sum_nonneg (s:=S ∩ T) (fun x _ => (hp x).1))
  change _ ≤ w y*w z+4*(w y*w z*(∑ x ∈ S ∩ T, p x))
  linarith only [eq,up,fine]

theorem joint_away (hp : Legal p) (hw : ∀ v, 0 ≤ w v)
    (hy : y ∉ X) (hz : z ∉ X) (F : Network V I) (r : V → Prop) :
    avg p (fun f => F.renew X p r w f y * F.renew X p r w f z) ≤ w y*w z +
      4*(gate r y * w y * w z*(∑ x ∈ F.near X y ∩ F.near X z, p x)) := by
  have up := add_nonneg (mul_nonneg (hw y) (hw z)) (mul_nonneg (by norm_num : (0:ℝ) ≤ 4)
    (mul_nonneg (mul_nonneg (mul_nonneg (gate_nonneg r y) (hw y)) (hw z))
      (sum_nonneg (s:=F.near X y ∩ F.near X z) (fun v _ => (hp v).1))))
  by_cases sy : F.safe X p r y
  · by_cases sz : F.safe X p r z
    · rw [gate,if_pos sy.1,one_mul]
      exact joint_safe hp hw hy hz sy sz
    simpa only [Network.renew,if_neg hz,if_neg sz,mul_zero,avg_const] using up
  simpa only [Network.renew,if_neg hy,if_neg sy,zero_mul,avg_const] using up

end

end Erdos917.Charge
