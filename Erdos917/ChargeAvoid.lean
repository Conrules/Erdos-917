import Erdos917.ChargeLaw

/-!
# Avoiding a set and selecting an isolated point
-/

namespace Erdos917.Charge
open Finset SimpleGraph
open scoped Classical

noncomputable section

open Draw

variable {V : Type*} [Fintype V] {p : V → ℝ} {x : V} {S T : Finset V}

def stay (p : V → ℝ) (S : Finset V) : ℝ := ∏ x ∈ S, (1-p x)

def keep (x : V) (f : V → Bool) : ℝ := if f x then 1 else 0

theorem no_mark (p : V → ℝ) (S : Finset V) : avg p (skip S) = stay p S := by
  let g (v : V) (b : Bool) : ℝ := if v ∈ S → b = false then 1 else 0
  have eq : skip S = fun f => ∏ v, g v (f v) := by
    funext f
    simp only [g,Fintype.prod_boole,skip,Miss]
    congr 1
  have one (v : V) : p v * g v true + (1-p v)*g v false = if v ∈ S then 1-p v else 1 := by
    by_cases e : v ∈ S <;> simp [g,e]
  rw [eq,avg_prod p g]
  simp_rw [one]
  rw [← prod_filter]
  simp [stay]

theorem alone (p : V → ℝ) (hx : x ∉ S) :
    avg p (fun f => keep x f * skip S f) = p x * stay p S := by
  let g (v : V) (b : Bool) : ℝ :=
    (if x = v → b = true then 1 else 0) * (if v ∈ S → b = false then 1 else 0)
  have eq (f : V → Bool) : keep x f * skip S f = ∏ v, g v (f v) := by
    have h : (∀ v, x = v → f v = true) ↔ f x = true := by simp
    simp only [g,prod_mul_distrib,Fintype.prod_boole,h,skip,Miss,keep]
    congr 2
  have one (v : V) : p v*g v true + (1-p v)*g v false =
      (if x = v then p v else 1) * (if v ∈ S then 1-p v else 1) := by
    by_cases e : x = v
    · subst v; simp [g,hx]
    by_cases d : v ∈ S <;> simp [g,e,d]
  simp_rw [eq]
  rw [avg_prod p g]
  simp_rw [one]
  rw [prod_mul_distrib,Fintype.prod_ite_eq x,← prod_filter]
  simp [stay]

theorem avg_keep (p : V → ℝ) (x : V) : avg p (keep x) = p x := by
  simpa [skip,Miss,stay] using alone p (notMem_empty x)

theorem avoid_both (p : V → ℝ) (S T : Finset V) :
    avg p (fun f => skip S f * skip T f) = stay p (S ∪ T) := by
  simp_rw [skip_mul]
  exact no_mark p (S ∪ T)

omit [Fintype V]

theorem Legal.stay_nonneg (h : Legal p) (S : Finset V) : 0 ≤ stay p S :=
  prod_nonneg fun v _ => sub_nonneg.mpr (h v).2

theorem Legal.stay_le (h : Legal p) (S : Finset V) : stay p S ≤ 1 :=
  prod_le_one (fun v _ => sub_nonneg.mpr (h v).2)
    (fun v _ => sub_le_self _ (h v).1)

theorem Legal.loss (h : Legal p) (S : Finset V) : 1 - stay p S ≤ ∑ v ∈ S, p v := by
  induction S using Finset.induction_on with
  | empty => simp [stay]
  | @insert v S hv ih =>
    rw [show stay p (insert v S) = (1-p v)*stay p S by
      unfold stay; rw [prod_insert hv],sum_insert hv]
    linarith only [ih,mul_le_of_le_one_right (h v).1 (h.stay_le S)]

theorem Legal.joint (h : Legal p) (S T : Finset V) :
    stay p (S ∪ T) - stay p S * stay p T ≤ ∑ v ∈ S ∩ T, p v := by
  have eq : stay p S * stay p T = stay p (S ∪ T) * stay p (S ∩ T) :=
    by unfold stay; rw [prod_union_inter]
  rw [eq,← mul_one_sub]
  exact (mul_le_of_le_one_left (sub_nonneg.mpr (h.stay_le _)) (h.stay_le _)).trans (h.loss _)

end

end Erdos917.Charge
