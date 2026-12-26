import Erdos917.Nullity
import Erdos917.Mass

/-!
# Positive propagation on a finite relation

Multiplication by one more than the order makes the linear system
strictly diagonally dominant. A unit input at the root gives a
nonnegative solution. Its positive support is forward closed.
All arithmetic here is over the rationals.
-/

namespace Erdos917.Propagation
open Finset Module
open scoped Classical

variable {V : Type*} [Fintype V]

noncomputable def factor (V : Type*) [Fintype V] : ℚ := Fintype.card V + 1
noncomputable def incoming (E : V → V → Prop) (v : V) := univ.filter fun u => E u v

noncomputable def op (E : V → V → Prop) : (V → ℚ) →ₗ[ℚ] (V → ℚ) where
  toFun p v := factor V * p v - ∑ u ∈ incoming E v, p u
  map_add' p q := by
    ext v
    simp only [Pi.add_apply,mul_add,sum_add_distrib]
    ring
  map_smul' a p := by
    ext v
    simp only [Pi.smul_apply,RingHom.id_apply,smul_eq_mul,mul_sum,mul_sub]
    ring

theorem minimum {p : V → ℚ} {E : V → V → Prop}
    (h : ∀ v, 0 ≤ op E p v) (v : V) : 0 ≤ p v := by
  obtain ⟨a,_,least⟩ := exists_min_image (univ : Finset V) p ⟨v,mem_univ v⟩
  refine le_trans ?_ (least v (mem_univ v))
  by_contra! neg
  have bound : ∑ _ ∈ incoming E a, p a ≤ ∑ u ∈ incoming E a, p u :=
    sum_le_sum fun u _ => least u (mem_univ u)
  rw [sum_const,nsmul_eq_mul] at bound
  have le : ((incoming E a).card : ℚ) ≤ Fintype.card V := by exact_mod_cast card_le_univ _
  have low : 0 ≤ ((Fintype.card V : ℚ)+1)*p a - ∑ u ∈ incoming E a, p u := h a
  linarith only [low,bound,neg,mul_le_mul_of_nonpos_right le neg.le]

theorem unique_zero {p : V → ℚ} {E : V → V → Prop}
    (eq : ∀ v, factor V * p v = ∑ u ∈ incoming E v, p u) : p = 0 := by
  have zero : op E p = 0 := funext fun v => sub_eq_zero.mpr (eq v)
  have a : op E (-p) = 0 := by rw [map_neg,zero,neg_zero]
  funext v
  have non := minimum (E := E) (p := p) (by simp [zero]) v
  have neg := minimum (E := E) (p := -p) (by simp [a]) v
  exact le_antisymm (neg_nonneg.mp neg) non

theorem onto (E : V → V → Prop) : Function.Surjective (op E) := by
  apply (LinearMap.injective_iff_surjective).mp
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro p hp
  exact unique_zero (E := E) fun v => sub_eq_zero.mp (congrFun hp v)

structure Solution (E : V → V → Prop) (r : V) (p : V → ℚ) : Prop where
  eq : ∀ v, factor V * p v = (if v = r then 1 else 0) + ∑ u ∈ incoming E v, p u
  nonneg : ∀ v, 0 ≤ p v

theorem solve (E : V → V → Prop) (r : V) : ∃ p, Solution E r p := by
  obtain ⟨p,hp⟩ := onto E (fun v => if v = r then 1 else 0)
  refine ⟨p,fun v => sub_eq_iff_eq_add.mp (congrFun hp v),minimum (E := E) (p := p) ?_⟩
  intro v
  rw [hp]
  dsimp only
  split <;> norm_num

variable {p : V → ℚ} {E : V → V → Prop} {r : V}

theorem Solution.positive (h : Solution E r p) {v : V} :
    0 < p v ↔ v = r ∨ ∃ u, E u v ∧ 0 < p u := by
  have pos : 0 < factor V := by unfold factor; positivity
  have sum : 0 ≤ ∑ u ∈ incoming E v, p u := sum_nonneg fun u _ => h.nonneg u
  constructor
  · intro hv
    by_cases same : v = r
    · exact Or.inl same
    have s := h.eq v
    rw [if_neg same,zero_add] at s
    have big := mul_pos pos hv
    rw [s] at big
    by_contra bad
    apply not_lt_of_ge _ big
    exact sum_nonpos fun u hu => not_lt.mp fun pu =>
      bad (Or.inr ⟨u,(mem_filter.mp hu).2,pu⟩)
  intro hvr
  apply pos_of_mul_pos_right _ pos.le
  rw [h.eq v]
  rcases hvr with eq | ⟨u,e,up⟩
  · rw [if_pos eq]
    exact add_pos_of_pos_of_nonneg one_pos sum
  have one : p u ≤ ∑ w ∈ incoming E v, p w :=
    single_le_sum (f := p) (fun w _ => h.nonneg w) (mem_filter.mpr ⟨mem_univ _,e⟩)
  exact add_pos_of_nonneg_of_pos (by split <;> norm_num) (up.trans_le one)

end Erdos917.Propagation
