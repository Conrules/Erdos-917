import Erdos917.ChargeFactors

/-!
# An exponential estimate for two products on intersecting sets
-/

namespace Erdos917.Charge
open Finset SimpleGraph
open scoped Classical

noncomputable section

variable {V : Type*} [Fintype V] {p : V → ℝ} {S T : Finset V} {r : ℝ}

def tilt (p : V → ℝ) (S : Finset V) (r : ℝ) (f : V → Bool) : ℝ :=
  ∏ z ∈ S, ratio (p z) r (f z)

omit [Fintype V] in
theorem tilt_pos (h : Legal p) (S : Finset V) (a : 0 ≤ r) (f : V → Bool) :
    0 < tilt p S r f := prod_pos fun v _ => ratio_pos (h v).1 a _

theorem avg_tilt (h : Legal p) (S : Finset V) (a : 0 ≤ r) : avg p (tilt p S r) = 1 := by
  let g (v : V) (b : Bool) := if v ∈ S then ratio (p v) r b else 1
  have eq : tilt p S r = fun f => ∏ v, g v (f v) := by
    funext f
    unfold g
    rw [← prod_filter]
    simp [tilt]
  rw [eq,avg_prod p g]
  apply prod_eq_one
  intro v _
  by_cases e : v ∈ S
  · simpa [g,e] using ratio_mean (h v).1 a
  simp [g,e]

theorem product_bound (hp : Legal p) (g : V → Bool → ℝ) (l : V → ℝ)
    (non : ∀ v b, 0 ≤ g v b) (local_bound : ∀ v,
      p v*g v true+(1-p v)*g v false ≤ Real.exp (l v)) :
    avg p (fun f => ∏ v, g v (f v)) ≤ Real.exp (∑ v, l v) := by
  rw [avg_prod,Real.exp_sum]
  apply prod_le_prod _ (fun v _ => local_bound v)
  exact fun v _ => add_nonneg (mul_nonneg (hp v).1 (non v _))
    (mul_nonneg (sub_nonneg.mpr (hp v).2) (non v _))

theorem tilt_pair (hp : Legal p) (S T : Finset V) :
    avg p (fun f => tilt p S 1 f * tilt p T 1 f) ≤ Real.exp (∑ z ∈ S ∩ T, p z) := by
  let g (v : V) (b : Bool) := (if v ∈ S then ratio (p v) 1 b else 1) *
    (if v ∈ T then ratio (p v) 1 b else 1)
  have eq (f : V → Bool) : tilt p S 1 f * tilt p T 1 f = ∏ v, g v (f v) := by
    unfold g
    rw [prod_mul_distrib,← prod_filter,← prod_filter]
    simp [tilt]
  simp_rw [eq]
  rw [show ∑ z ∈ S ∩ T, p z = ∑ z, if z ∈ S ∩ T then p z else 0 by
    rw [← sum_filter]; congr 1; ext; simp]
  apply product_bound hp g
  · intro v b
    have hv := (ratio_pos (hp v).1 (show (0:ℝ) ≤ 1 by norm_num) b).le
    unfold g
    split_ifs <;> positivity
  · intro v
    have mean := ratio_mean (hp v).1 (show (0:ℝ) ≤ 1 by norm_num)
    by_cases s : v ∈ S <;> by_cases t : v ∈ T
    · simpa [g,s,t] using ratio_pair (hp v).1
    · simp [g,s,t,mean]
    · simp [g,s,t,mean]
    · simp [g,s,t]

theorem tilt_inverse (hp : Legal p) (up : ∀ v, p v ≤ 1/2)
    (a : 0 ≤ r) (b : r ≤ 1/4) (S T : Finset V) :
    avg p (fun f => tilt p S 1 f / tilt p T r f) ≤
      Real.exp (r^2*(∑ z ∈ T, p z) - r*(∑ z ∈ S ∩ T, p z)/4) := by
  let g (v : V) (d : Bool) := (if v ∈ S then ratio (p v) 1 d else 1) /
    (if v ∈ T then ratio (p v) r d else 1)
  let l (v : V) := (if v ∈ T then r^2*p v else 0) -
    if v ∈ S ∩ T then r*p v/4 else 0
  have sum : ∑ v, l v = r^2*(∑ z ∈ T, p z) - r*(∑ z ∈ S ∩ T, p z)/4 := by
    unfold l
    rw [sum_sub_distrib,← sum_filter,← sum_filter,← sum_div,← mul_sum,← mul_sum]
    rw [show univ.filter (· ∈ S ∩ T) = S ∩ T by ext; simp]
    simp
  have eq (f : V → Bool) : tilt p S 1 f / tilt p T r f = ∏ v, g v (f v) := by
    unfold g
    rw [prod_div_distrib,← prod_filter,← prod_filter]
    simp [tilt]
  simp_rw [eq]
  rw [← sum]
  apply product_bound hp g l
  · intro v d
    have h₁ := ratio_pos (hp v).1 (show (0:ℝ) ≤ 1 by norm_num) d
    have h₂ := ratio_pos (hp v).1 a d
    unfold g
    split_ifs <;> positivity
  · intro v
    have mean := ratio_mean (hp v).1 (show (0:ℝ) ≤ 1 by norm_num)
    by_cases s : v ∈ S <;> by_cases t : v ∈ T
    · simpa [g,l,s,t] using ratio_both_bound (hp v).1 (up v) a b
    · simp [g,l,s,t,mean]
    · simpa [g,l,s,t] using ratio_inverse_bound (hp v).1 a
    · simp [g,l,s,t]

end

end Erdos917.Charge
