import Erdos917.ChargeJoint

/-!
# Bounding the change of the quadratic penalty by weighted triangles
-/

namespace Erdos917.Charge
open Finset SimpleGraph
open scoped Classical

noncomputable section

variable {V I : Type*} [Fintype V] {F : Network V I} {d : Rates} {i : I}
    {X Y U : Finset V} {x y z : V} {w g : V → ℝ} {a q τ : ℝ}
    {p : V → ℝ} {r : V → Prop} {f : V → Bool}

open Draw

theorem restrict_pairs (F : Network V I) (i : I) (u : V → V → ℝ)
    (thin : ∀ y z, y ∈ F.part i ∨ z ∈ F.part i → u y z ≤ 0)
    (zero : ∀ y z, ¬F.graph.Adj y z → u y z = 0) :
    ∑ y, ∑ z, u y z ≤ ∑ y ∈ F.away i, ∑ z ∈ F.near (F.away i) y, u y z := by
  rw [split_sum F i (fun y => ∑ z, u y z)]
  have drop : ∑ y ∈ F.part i, ∑ z, u y z ≤ 0 :=
    sum_nonpos fun y hy => sum_nonpos fun z _ => thin y z (Or.inl hy)
  refine le_trans (add_le_of_nonpos_left drop) ?_
  apply sum_le_sum
  intro y _
  rw [split_sum F i (u y)]
  have d : ∑ z ∈ F.part i, u y z ≤ 0 := sum_nonpos fun z hz => thin y z (Or.inr hz)
  apply (add_le_of_nonpos_left d).trans
  rw [Network.near,sum_filter]
  apply sum_le_sum
  intro z _
  split
  · exact le_rfl
  exact (zero y z (by assumption)).le

theorem penalty_loss (hp : Legal p) (hw : ∀ v, 0 ≤ w v)
    (F : Network V I) (d : Rates) (i : I) (r : V → Prop) :
    let X := F.part i
    let Y := F.away i
    avg p (fun f => F.penalty d (F.renew X p r w f))-F.penalty d w ≤
      4*F.triples X Y p w (gate r) := by
  intro X Y
  let z (f : V → Bool) := F.renew X p r w f
  let u (x y : V) := F.unitCost d x y * avg p (fun f => z f x*z f y) -
    F.unitCost d x y * (w x*w y)
  have eq : avg p (fun f => F.penalty d (z f))-F.penalty d w = ∑ x, ∑ y, u x y := by
    simp only [Network.penalty,u,avg_sum,avg_smul,sum_sub_distrib]
  have thin (x y) (h : x ∈ X ∨ y ∈ X) : u x y ≤ 0 :=
    sub_nonpos.mpr (mul_le_mul_of_nonneg_left (joint_either hp hw h F r) (cost_range _ _ _ _).1)
  have zero (x y) (h : ¬F.graph.Adj x y) : u x y = 0 := by
    simp [u,Network.unitCost,h]
  change avg p (fun f => F.penalty d (z f))-F.penalty d w ≤ _
  rw [eq,triples_eq,mul_sum]
  apply (restrict_pairs F i u thin zero).trans
  apply sum_le_sum
  intro x hx
  rw [mul_sum]
  apply sum_le_sum
  intro y hy
  have ne (v) (hv : v ∈ Y) : v ∉ X := fun e => in_away.mp hv (in_part.mp e)
  have high := joint_away hp hw (ne x hx) (ne y (near_mem.mp hy).1) F r
  let err := 4*(gate r x * w x * w y * (∑ v ∈ F.near X x ∩ F.near X y, p v))
  have pos : 0 ≤ err := mul_nonneg (by norm_num)
    (mul_nonneg (mul_nonneg (mul_nonneg (gate_nonneg r x) (hw x)) (hw y))
      (sum_nonneg fun v _ => (hp v).1))
  obtain ⟨l,b⟩ := cost_range F d x y
  change avg p (fun f => z f x * z f y) ≤ w x * w y + err at high
  change u x y ≤ err
  unfold u
  linarith only [mul_le_mul_of_nonneg_left high l,mul_le_of_le_one_left pos b]

omit [Fintype V] in
theorem triples_scale (F : Network V I) (X Y : Finset V) (g w r : V → ℝ) (τ : ℝ) :
    F.triples X Y (pulse τ g) w r = τ*F.triples X Y g w r := by
  simp only [Network.triples,pulse,mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

end

end Erdos917.Charge
