import Erdos917.WeightedHoles
import Erdos917.DoubleArcs

/-!
# Realize the unused row allocation as weights on vertices
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

open Concentration

variable {V : Type*} {F : SimpleGraph V} {X : Finset V} {e : V → ℝ}
    {T H q : ℝ}

structure RowWeights (F : SimpleGraph V) (X : Finset V) (e : V → ℝ) (T q : ℝ) (v : V → ℝ) :
    Prop where
  non : ∀ x ∈ X, 0 ≤ v x
  top : ∀ x ∈ X, v x ≤ 1
  pay : ∀ x ∈ X, v x = 0 ∨ 0 < T ∧ T*v x ≤ T-e x
  cliques : ∀ S ⊆ X, Complete F S → ∑ x ∈ S, v x ≤ 1
  mass : ∑ x ∈ X, v x = X.card-q

theorem clipped_clique (p : Prices F e X T T) (ht : 0 ≤ T)
    {S : Finset V} (sub : S ⊆ X) (cl : Complete F S) :
    ∑ x ∈ S, max 0 (T-e x) ≤ T := by
  let K := S.filter (fun x => 0 ≤ T-e x)
  have sk : K ⊆ S := filter_subset _ _
  have val := (Demand.clique_price p ht (sk.trans sub)
    (fun x hx y hy => cl x (sk hx) y (sk hy))).2
  have eq (x) (_ : x ∈ S) : max 0 (T-e x) = if 0 ≤ T-e x then T-e x else 0 := by
    split_ifs with h
    · exact max_eq_right h
    exact max_eq_left (not_le.mp h).le
  rw [sum_congr rfl eq,← sum_filter]
  exact val

theorem row_weights_exist (p : Prices F e X T T) (share : RowShare T H X.card q)
    (fee : ∑ x ∈ X, e x ≤ H) :
    ∃ v, RowWeights F X e T q v := by
  by_cases sat : q = X.card
  · refine ⟨fun _ => 0,fun _ _ => le_rfl,fun _ _ => zero_le_one,fun _ _ => Or.inl rfl,
      ?_,by simp [sat]⟩
    intro S sub cl
    simp
  obtain ⟨pos,cap⟩ := share.full.resolve_left sat
  have rest := sub_pos.mpr (lt_of_le_of_ne share.cap sat)
  let w := fun x => max 0 (T-e x)
  let a := ∑ x ∈ X, w x
  have lb : T*(X.card-q) ≤ a := by
    have raw := sum_le_sum (s:=X) fun x _ => le_max_right 0 (T-e x)
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul] at raw
    unfold a w
    linarith only [raw,fee,cap]
  have pa := lt_of_lt_of_le (mul_pos pos rest) lb
  let k := ((X.card:ℝ)-q)/a
  have hk : 0 ≤ k := (div_pos rest pa).le
  have kt : k*T ≤ 1 := by
    unfold k
    rw [div_mul_eq_mul_div,div_le_iff₀ pa,one_mul,mul_comm]
    exact lb
  refine ⟨fun x => k*w x,fun x _ => mul_nonneg hk (le_max_left _ _),?_,?_,?_,?_⟩
  · intro x hx
    exact (mul_le_mul_of_nonneg_left (max_le pos.le (sub_le_self _ (p.non x hx))) hk).trans kt
  · intro x hx
    unfold w
    rcases le_total (T-e x) 0 with h|h
    · exact Or.inl (by rw [max_eq_left h,mul_zero])
    right
    refine ⟨pos,?_⟩
    rw [max_eq_right h,← mul_assoc,mul_comm T]
    exact (mul_le_mul_of_nonneg_right kt h).trans_eq (one_mul _)
  · intro S sub cl
    rw [← mul_sum]
    exact (mul_le_mul_of_nonneg_left (clipped_clique p pos.le sub cl) hk).trans kt
  rw [← mul_sum]
  exact div_mul_cancel₀ _ pa.ne'

end Erdos917
