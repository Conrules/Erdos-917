import Erdos917.DrawLaw

/-!
# Counting tuples of columns through a specified pair of rows
-/

namespace Erdos917.Draw
open Finset SimpleGraph
open scoped Classical

variable {V I : Type*} [Fintype V] [Fintype I] {N : V → Finset V}
  {R : V → V → Finset V} {k : ℝ}


/-- Common rows of a tuple of columns. -/
noncomputable def core (N : V → Finset V) (f : I → V) : Finset V :=
  univ.filter fun x => ∀ i, f i ∈ N x

noncomputable def co (N : V → Finset V) (z : V × V) : ℝ :=
  ((N z.1 ∩ N z.2).card : ℝ)

/-- At the coordinates in D the column must also be a conflict for the pair. -/
def Meets (N : V → Finset V) (R : V → V → Finset V) (D : Finset I)
    (z : V × V) (f : I → V) : Prop :=
  z.1 ∈ core N f ∧ z.2 ∈ core N f ∧ ∀ i ∈ D, f i ∈ R z.1 z.2

theorem through (N : V → Finset V) (R : V → V → Finset V) (D : Finset I) (z : V × V) :
    (∑ f : I → V, if Meets N R D z f then (1:ℝ) else 0) =
      (((N z.1 ∩ N z.2) ∩ R z.1 z.2).card:ℝ)^D.card *
        co N z^(Fintype.card I-D.card) := by
  let g (i : I) (v : V) := if v ∈ N z.1 ∩ N z.2 ∧ (i ∈ D → v ∈ R z.1 z.2)
    then (1:ℝ) else 0
  have eq (f : I → V) :
      (if Meets N R D z f then (1:ℝ) else 0) = ∏ i, g i (f i) := by
    simp only [g,Fintype.prod_boole,Meets,core,mem_filter,mem_univ,true_and,mem_inter,
      forall_and,and_assoc]
    try congr 2
  have one (i : I) :
      (∑ v, g i v) = if i ∈ D then (((N z.1 ∩ N z.2) ∩ R z.1 z.2).card:ℝ)
        else co N z := by
    unfold g
    rw [sum_boole]
    by_cases h : i ∈ D
    · simp [h,← mem_inter]
    simp [h,co,-mem_inter]
  simp_rw [eq]
  rw [← Fintype.prod_sum g]
  simp_rw [one]
  rw [prod_ite]
  have neg : univ.filter (fun i => i ∉ D) = univ \ D := by ext; simp
  rw [neg,prod_const,prod_const,card_sdiff_of_subset (subset_univ D),card_univ]
  simp

noncomputable def costs (N : V → Finset V) (R : V → V → Finset V) (D : Finset I)
    (f : I → V) : ℝ := ∑ z, if Meets N R D z f then (1:ℝ) else 0

theorem estimate (N : V → Finset V) (size : ∀ x z, ((R x z).card:ℝ) ≤ k) (D : Finset I) :
    ∑ f, costs N R D f ≤ k^D.card * ∑ z, co N z^(Fintype.card I-D.card) := by
  unfold costs
  rw [sum_comm,mul_sum]
  refine sum_le_sum fun z _ => ?_
  rw [through]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (Nat.cast_nonneg _) ((Nat.cast_le.mpr
      (card_le_card inter_subset_right)).trans (size _ _)) _)
    (pow_nonneg (Nat.cast_nonneg _) _)

end Erdos917.Draw
