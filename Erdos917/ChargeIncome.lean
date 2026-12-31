import Erdos917.ChargeRenew

/-!
# Expected change of the vertex contribution inside the sampled class
-/

namespace Erdos917.Charge
open Finset SimpleGraph
open scoped Classical

noncomputable section

variable {V I : Type*} [Fintype V] {F : Network V I} {d : Rates} {i : I}
    {X Y U : Finset V} {x y z : V} {w g : V → ℝ} {a q τ : ℝ}
    {p : V → ℝ} {r : V → Prop} {f : V → Bool}

open Draw

omit [Fintype V] in
theorem skip_utility (a b u : ℝ) (S : Finset V) (f : V → Bool) :
    utility a b (u * skip S f) = utility a b u * skip S f := by
  unfold skip
  split <;> simp [utility_zero]

omit [Fintype V] in
theorem exposure_scale (F : Network V I) (X : Finset V) (g : V → ℝ) (τ : ℝ) (y : V) :
    F.expose X (pulse τ g) y = τ*F.expose X g y := by
  simp only [Network.expose,pulse,mul_sum]

theorem own_loss (ha : 0 < a) (d : Rates) (hp : Legal p) (hw : 0 ≤ w x)
    (hx : x ∈ X) (F : Network V I) (r : V → Prop) :
    utility a d.b (w x) - avg p (fun f => utility a d.b (F.renew X p r w f x)) ≤
      w x * p x + w x * F.expose X p x := by
  simp only [Network.renew,if_pos hx,skip_utility]
  rw [avg_smul,no_mark,← mul_one_sub,← mul_add]
  have n : x ∉ F.near X x := fun e => (near_mem.mp e).2.ne rfl
  have h := hp.loss (insert x (F.near X x))
  rw [sum_insert n] at h
  exact (mul_le_mul_of_nonneg_right (utility_upper ha d.length hw)
    (sub_nonneg.mpr (hp.stay_le _))).trans (mul_le_mul_of_nonneg_left h hw)

theorem Trial.hits_own (h : Trial w g) (c : Control F d w) (i : I) :
    F.hits (F.part i) (F.part i) g w ≤ ∑ x ∈ F.part i, g x := by
  rw [flip_hits]
  refine sum_le_sum fun x hx => ?_
  by_cases z : g x = 0
  · simp [z]
  exact mul_le_of_le_one_right (h.non x) (c.near_own hx (h.supp x z))

theorem Trial.hits_far (h : Trial w g) (c : Control F d w) (i : I) :
    F.hits (F.part i) (F.away i) g w ≤ d.t*∑ x ∈ F.part i, g x := by
  rw [flip_hits,mul_sum]
  refine sum_le_sum fun x hx => ?_
  by_cases z : g x = 0
  · simp [z]
  rw [mul_comm (g x)]
  exact mul_le_mul_of_nonneg_right (c.near_away hx (h.supp x z)) (h.non x)

theorem Trial.income (h : Trial w g) (c : Control F d w) (ha : 0 < a)
    (lo : 0 < τ) (hi : τ ≤ 1/256) (i : I) (r : V → Prop) :
    let p := pulse τ g
    let X := F.part i
    ∑ x ∈ X, (utility a d.b (w x)-avg p (fun f => utility a d.b (F.renew X p r w f x))) ≤
      2*τ*∑ x ∈ X, g x := by
  intro p X
  have b := sum_le_sum (s:=X) fun x hx => own_loss ha d (h.legal lo hi) (c.non x) hx F r
  apply b.trans
  rw [sum_add_distrib]
  have one : ∑ x ∈ X, w x*p x ≤ τ*∑ x ∈ X, g x := by
    rw [mul_sum]
    exact sum_le_sum fun x _ => mul_le_of_le_one_left ((h.legal lo hi) x).1
      ((c.half x).trans (by norm_num))
  have two : ∑ x ∈ X, w x * F.expose X p x ≤ τ*∑ x ∈ X, g x := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (h.hits_own c i) lo.le)
    unfold p X Network.hits
    simp only [exposure_scale,mul_sum]
    exact sum_le_sum fun _ _ => le_of_eq (by ring)
  change (∑ x ∈ X, w x * p x) + (∑ x ∈ X, w x * F.expose X p x) ≤ _
  linarith only [one,two]

end

end Erdos917.Charge
