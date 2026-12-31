import Erdos917.SelectorTriples
import Erdos917.SelectorExchange

/-!
# Charging a triangle to an edge whose sampled index occurs once
-/

namespace Erdos917.Selector
open Finset SimpleGraph
open scoped Classical

noncomputable section

variable {V I : Type*} [Fintype V] [Fintype I] {A N : V → Finset V}
  {R : V → V → Finset V} {k L : ℝ} {x y z : V} {a b c : I}

def mark (A : V → Finset V) (R : V → V → Finset V) (f : I → V)
    (z x w : V) (i : I × I × I) : ℝ :=
  if i.1 ≠ i.2.1 ∧ i.1 ≠ i.2.2 ∧ x ∈ link A R (f i.2.1) z ∧
    w ∈ link A R (f i.2.2) z ∧ w ∈ link A R (f i.1) x then 1 else 0

def wedge (A : V → Finset V) (R : V → V → Finset V) (f : I → V)
    (z x w : V) : ℝ := ∑ i, mark A R f z x w i

def wedges (A : V → Finset V) (R : V → V → Finset V) (f : I → V) : ℝ :=
  ∑ z, ∑ x, ∑ w, wedge A R f z x w

omit [Fintype I] in
theorem mark_nonneg (A : V → Finset V) (R : V → V → Finset V) (f : I → V)
    (z x w : V) (i : I × I × I) : 0 ≤ mark A R f z x w i := by
  unfold mark
  split <;> norm_num

theorem wedge_nonneg (A : V → Finset V) (R : V → V → Finset V) (f : I → V)
    (z x w : V) : 0 ≤ wedge A R f z x w :=
  sum_nonneg fun i _ => mark_nonneg A R f z x w i

theorem wedges_nonneg (A : V → Finset V) (R : V → V → Finset V) (f : I → V) :
    0 ≤ wedges A R f :=
  sum_nonneg fun z _ => sum_nonneg fun x _ => sum_nonneg fun w _ =>
    wedge_nonneg A R f z x w

theorem wedge_pos {f : I → V} {w : V} (ab : a ≠ b) (ac : a ≠ c)
    (zx : x ∈ link A R (f b) z) (zw : w ∈ link A R (f c) z) (xw : w ∈ link A R (f a) x) :
    1 ≤ wedge A R f z x w := by
  have step := single_le_sum (s:=univ) (f:=mark A R f z x w)
    (fun i _ => mark_nonneg A R f z x w i) (mem_univ (a,b,c))
  exact le_trans (by simp [mark,ab,ac,zx,zw,xw]) step

omit [Fintype I] in
theorem mark_total (A : V → Finset V) (R : V → V → Finset V) (f : I → V)
    (ab : a ≠ b) (ac : a ≠ c) :
    (∑ z, ∑ x, ∑ w, mark A R f z x w (a,b,c)) = trip A R (f a) (f b) (f c) := by
  unfold trip
  refine sum_congr rfl fun z _ => ?_
  rw [← sum_subset (subset_univ (link A R (f b) z)) (by
    intro x _ hx
    simp [mark,hx])]
  refine sum_congr rfl fun x hx => ?_
  rw [← sum_subset (subset_univ (link A R (f c) z)) (by
    intro w _ hw
    simp [mark,hw])]
  exact sum_congr rfl fun w hw => by simp [mark,ab,ac,hx,hw]

theorem mark_sum (A : V → Finset V) (hk : 1 ≤ k)
    (size : ∀ x z, ((R x z).card:ℝ) ≤ k) (hL : 1 ≤ L)
    (sparse : ∀ y x, ((link A R y x).card:ℝ) ≤ 2*L*k)
    (n : 0 < Fintype.card V) (scale : (Fintype.card V:ℝ) ≤ k^2) (i : I × I × I) :
    (∑ f : I → V, ∑ z, ∑ x, ∑ w, mark A R f z x w i) ≤
      (Fintype.card (I → V):ℝ)*(6*L^2*k^3) := by
  obtain ⟨a,b,c⟩ := i
  have kp : 0 < k := by linarith
  by_cases ab : a ≠ b
  · by_cases ac : a ≠ c
    · simp_rw [mark_total A R _ ab ac]
      exact average n ab ac (trip_bound A hk size hL sparse scale)
    simp [mark,ac]
    positivity
  simp [mark,ab]
  positivity

theorem regroup (g : V → V → V → I → ℝ) :
    (∑ z, ∑ x, ∑ w, ∑ i, g z x w i) = ∑ i, ∑ z, ∑ x, ∑ w, g z x w i := by
  rw [sum_comm (f:=fun i z => ∑ x, ∑ w, g z x w i)]
  refine sum_congr rfl fun z _ => ?_
  rw [sum_comm (f:=fun i x => ∑ w, g z x w i)]
  exact sum_congr rfl fun x _ => sum_comm

theorem wedges_sum (I : Type*) [Fintype I] (A : V → Finset V) (hk : 1 ≤ k)
    (size : ∀ x z, ((R x z).card:ℝ) ≤ k) (hL : 1 ≤ L)
    (sparse : ∀ y x, ((link A R y x).card:ℝ) ≤ 2*L*k)
    (n : 0 < Fintype.card V) (scale : (Fintype.card V:ℝ) ≤ k^2) :
    (∑ f : I → V, wedges A R f) ≤
      (Fintype.card (I → V):ℝ)*(6*(Fintype.card I:ℝ)^3*L^2*k^3) := by
  simp_rw [wedges,wedge,regroup (mark A R _)]
  rw [sum_comm]
  have total := sum_le_sum (s:=univ) fun (i : I × I × I) _ =>
    mark_sum A hk size hL sparse n scale i
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_prod,Fintype.card_prod] at total
  push_cast at total
  exact total.trans_eq (by ring)

end

end Erdos917.Selector
