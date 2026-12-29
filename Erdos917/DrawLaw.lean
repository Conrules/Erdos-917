import Erdos917.FitResidual
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Independent vertex samples and conditioning on a retained vertex
-/

namespace Erdos917.Draw
open Finset SimpleGraph
open scoped Classical

variable {V : Type*} [Fintype V] {x : V} {S T W : Finset V} {p : ℝ}


noncomputable def coin (p : ℝ) (b : Bool) : ℝ := if b then p else 1-p

noncomputable def mass (p : ℝ) (f : V → Bool) : ℝ := ∏ v, coin p (f v)

noncomputable def atPoint (p : ℝ) (x : V) (f : V → Bool) : ℝ :=
  if f x then mass p f else 0

def Miss (S : Finset V) (f : V → Bool) : Prop := ∀ v ∈ S, f v = false

noncomputable def skip (S : Finset V) (f : V → Bool) : ℝ := if Miss S f then 1 else 0

theorem nonneg (a : 0 ≤ p) (b : p ≤ 1) (f : V → Bool) : 0 ≤ mass p f := by
  apply prod_nonneg
  intro v _
  unfold coin
  split <;> linarith

theorem total (p : ℝ) : ∑ f : V → Bool, mass p f = 1 := by
  unfold mass
  rw [← Fintype.prod_sum (fun (_ : V) (b : Bool) => coin p b)]
  simp [coin]

omit [Fintype V] in
theorem skip_mul (S T : Finset V) (f : V → Bool) :
    skip S f * skip T f = skip (S ∪ T) f := by
  have h : Miss (S ∪ T) f ↔ Miss S f ∧ Miss T f := by
    simp only [Miss,mem_union,or_imp,forall_and]
  unfold skip
  simp only [h]
  split_ifs <;> first | norm_num <;> done | tauto

theorem avoid (p : ℝ) (h : x ∉ S) :
    ∑ f, atPoint p x f * skip S f = p*(1-p)^S.card := by
  let g (v : V) (b : Bool) := coin p b * (if x = v → b = true then (1:ℝ) else 0) *
    (if v ∈ S → b = false then (1:ℝ) else 0)
  have left (f : V → Bool) :
      atPoint p x f * skip S f = ∏ v, g v (f v) := by
    have eq : (∀ v, x = v → f v = true) ↔ f x = true := by simp
    simp only [g,prod_mul_distrib,Fintype.prod_boole,eq,atPoint,mass,skip,Miss]
    by_cases z : f x = true
    · rw [if_pos z,if_pos z,mul_one]
      congr 2
    · rw [if_neg z,if_neg z,mul_zero,zero_mul,zero_mul]
  have right (v : V) :
      (∑ b, g v b) = (if x = v then p else 1) * (if v ∈ S then 1-p else 1) := by
    rw [Fintype.sum_bool]
    by_cases e : x = v
    · subst v
      simp [g,coin,h]
    by_cases t : v ∈ S <;> simp [g,coin,e,t]
  simp_rw [left]
  rw [← Fintype.prod_sum g]
  simp_rw [right]
  rw [prod_mul_distrib,Fintype.prod_ite_eq x (fun _ => p),
    ← prod_filter (fun v => v ∈ S) (fun _ => 1-p)]
  simp

theorem retained (p : ℝ) (x : V) : ∑ f, atPoint p x f = p := by
  simpa [skip,Miss] using avoid p (notMem_empty x)

end Erdos917.Draw
