import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# Pruning small fibers by a finite maximization

For several projections out of the same finite set, maximize the
number of retained elements minus a charge for each distinct projected
value. A fiber with too few elements would make deletion profitable.
-/

namespace Erdos917
open Finset
open scoped Classical

variable {X B D : Type*} [Fintype D]

/-- The total number of different values used by a family of projections. -/
noncomputable def footprint (p : D → X → B) (S : Finset X) : ℕ :=
  ∑ d, (S.image (p d)).card

/-- A sufficiently rich set contains a nonempty subset all of whose
nonempty projection fibers have size at least `q`. -/
theorem prune (p : D → X → B) (S : Finset X) {q : ℝ} (hq : 0 ≤ q)
    (hs : q * footprint p S < S.card) :
    ∃ T ⊆ S, T.Nonempty ∧
      ∀ x ∈ T, ∀ d, q ≤ ((T.filter fun y => p d y = p d x).card : ℝ) := by
  let score (T : Finset X) : ℝ := T.card - q * footprint p T
  obtain ⟨T,hT,opt⟩ := exists_max_image S.powerset score ⟨S,mem_powerset.mpr (Subset.refl _)⟩
  have pos : 0 < score T :=
    lt_of_lt_of_le (sub_pos.mpr hs) (opt S (mem_powerset.mpr (Subset.refl _)))
  refine ⟨T,mem_powerset.mp hT,?_,?_⟩
  · by_contra he
    rw [not_nonempty_iff_eq_empty.mp he] at pos
    simp [score,footprint] at pos
  intro x hx d
  let U := T.filter fun y => ¬ p d y = p d x
  have sub : U ⊆ T := filter_subset _ _
  have lt : (U.image (p d)).card < (T.image (p d)).card := by
    apply card_lt_card
    refine ⟨image_subset_image sub,?_⟩
    intro rev
    obtain ⟨y,hy,e⟩ := mem_image.mp (rev (mem_image_of_mem _ hx))
    exact (mem_filter.mp hy).2 e
  have drop : footprint p U < footprint p T :=
    sum_lt_sum (fun i _ => card_le_card (image_subset_image sub)) ⟨d,mem_univ _,lt⟩
  have step : (footprint p U : ℝ) + 1 ≤ footprint p T := by exact_mod_cast drop
  have saved := mul_le_mul_of_nonneg_left step hq
  have le := opt U (mem_powerset.mpr (sub.trans (mem_powerset.mp hT)))
  have eq : ((T.filter fun y => p d y = p d x).card : ℝ) + U.card = T.card := by
    exact_mod_cast card_filter_add_card_filter_not (s := T) (fun y => p d y = p d x)
  unfold score at le
  linarith only [le,eq,saved]

/-- First pass to a color class. Then prune all projections together. -/
theorem monochromePrune [Fintype B] {C : Type*} [Fintype C]
    (p : D → X → B) (c : X → C) (S : Finset X) {q : ℝ} (hq : 0 ≤ q)
    (hs : Fintype.card C * (q * (Fintype.card D * (Fintype.card B : ℝ))) < S.card) :
    ∃ T ⊆ S, T.Nonempty ∧ (∀ x ∈ T, ∀ y ∈ T, c x = c y) ∧
      ∀ x ∈ T, ∀ d, q ≤ ((T.filter fun y => p d y = p d x).card : ℝ) := by
  let fiber (a : C) := S.filter fun x => c x = a
  have total : ∑ a, ((fiber a).card : ℝ) = S.card := by
    have eq (a : C) : ((fiber a).card : ℝ) = ∑ x ∈ S, if c x = a then (1 : ℝ) else 0 := by
      rw [sum_boole]
    simp_rw [eq]
    rw [sum_comm]
    simp
  have large : ∃ a, q * (Fintype.card D * (Fintype.card B : ℝ)) < (fiber a).card := by
    by_contra! small
    have le := sum_le_sum (s := univ) fun a _ => small a
    rw [total, sum_const, card_univ, nsmul_eq_mul] at le
    exact hs.not_ge le
  obtain ⟨a,ha⟩ := large
  have le : footprint p (fiber a) ≤ Fintype.card D * Fintype.card B := by
    unfold footprint
    calc
      _ ≤ ∑ _d : D, Fintype.card B := sum_le_sum fun _ _ => card_le_univ _
      _ = _ := by simp
  have cost : q * footprint p (fiber a) < (fiber a).card :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left (by exact_mod_cast le) hq) ha
  obtain ⟨T,ht,ne,rich⟩ := prune p (fiber a) hq cost
  exact ⟨T,ht.trans (filter_subset _ _),ne,fun _ hx _ hy =>
    (mem_filter.mp (ht hx)).2.trans (mem_filter.mp (ht hy)).2.symm, rich⟩

end Erdos917
