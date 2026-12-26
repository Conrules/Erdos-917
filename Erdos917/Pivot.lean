import Erdos917.Flow
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Recovering designated missing entries

Mark at most one point per witness set. Give it weight larger
than the sum of the other weights in that set. A missing matrix
entry can be left out of the data if it is marked in a witness
set all of whose entries in this column are missing. The same
principle can be used on rows at the same time.
-/

namespace Erdos917
open Finset
open scoped Classical

variable {X Y I J : Type*}

/-- The mark need be unique only within the witness set being used. -/
def CanDrop (H : X → Y → Prop) (P : I → Set X) (m : I → X → Prop) (x : X) (y : Y) : Prop :=
  ∃ i, x ∈ P i ∧ (∀ u ∈ P i, m i u ↔ u = x) ∧ ∀ u ∈ P i, ¬H u y

theorem CanDrop.missing {H : X → Y → Prop} {P : I → Set X} {m : I → X → Prop}
    {x : X} {y : Y} (h : CanDrop H P m x y) : ¬H x y := by
  obtain ⟨_,hx,_,off⟩ := h
  exact off _ hx

variable [Fintype X]

noncomputable def peak (m : I → X → Prop) (i : I) (x : X) : ℚ :=
  1 + if m i x then (Fintype.card X : ℚ) + 1 else 0

theorem peak_pos (m : I → X → Prop) (i : I) (x : X) : 0 < peak m i x := by
  unfold peak
  split <;> positivity

theorem CanDrop.at_max {H : X → Y → Prop} {P : I → Set X} {m : I → X → Prop}
    {x : X} {y : Y} (h : CanDrop H P m x y) (f : X → ℚ)
    (sums : ∀ i, ∑ u ∈ univ.filter (· ∈ P i), peak m i u * f u = 0)
    (largest : ∀ u, ¬H u y → |f u| ≤ |f x|) : f x = 0 := by
  obtain ⟨i,hx,one,off⟩ := h
  let T := univ.filter (· ∈ P i)
  have tx : x ∈ T := mem_filter.mpr ⟨mem_univ _,hx⟩
  let n : ℚ := Fintype.card X
  have eq (u) (hu : u ∈ T) :
      peak m i u * f u = f u + if u = x then (n+1) * f u else 0 := by
    simp only [peak,one u (mem_filter.mp hu).2,add_mul,one_mul,ite_mul,zero_mul,n]
  have sum : ∑ u ∈ T, peak m i u * f u = 0 := sums i
  rw [sum_congr rfl eq,sum_add_distrib,sum_ite_eq',if_pos tx] at sum
  have le : |∑ u ∈ T, f u| ≤ n * |f x| := by
    calc
      _ ≤ ∑ u ∈ T, |f u| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _u ∈ T, |f x| :=
        sum_le_sum fun u hu => largest u (off u (mem_filter.mp hu).2)
      _ ≤ n * |f x| := by
        rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_univ _)) (abs_nonneg _)
  have nz : 0 ≤ n + 1 := by unfold n; positivity
  rw [eq_neg_of_add_eq_zero_left sum,abs_neg,abs_mul,abs_of_nonneg nz] at le
  exact abs_eq_zero.mp (le_antisymm (by linarith only [le]) (abs_nonneg _))

variable [Fintype Y] {H E : X → Y → Prop} {P : I → Set X} {Q : J → Set Y}
    {m : I → X → Prop} {n : J → Y → Prop}

private theorem off_max (w : X → Y → ℚ) {u : X} {v : Y} (off : ¬H u v) :
    ∃ x y, ¬H x y ∧ ∀ z t, ¬H z t → |w z t| ≤ |w x y| := by
  let T := univ.filter (fun z : X × Y => ¬H z.1 z.2)
  have uv : (u,v) ∈ T := mem_filter.mpr ⟨mem_univ (u,v),off⟩
  obtain ⟨p,hp,best⟩ := T.exists_max_image (fun z => |w z.1 z.2|) ⟨(u,v),uv⟩
  refine ⟨p.1,p.2,(mem_filter.mp hp).2,?_⟩
  intro z t ht
  have mem : (z,t) ∈ T := mem_filter.mpr ⟨mem_univ (z,t),ht⟩
  exact best (z,t) mem

/-- Recovery works even when the marked entries depend on one another. -/
theorem recover_off
    (ok : ∀ x y, E x y → CanDrop H P m x y ∨ CanDrop (fun v u => H u v) Q n y x)
    (w : X → Y → ℚ)
    (rows : ∀ u j, ∑ v ∈ univ.filter (· ∈ Q j), peak n j v * w u v = 0)
    (cols : ∀ i v, ∑ u ∈ univ.filter (· ∈ P i), peak m i u * w u v = 0)
    (data : ∀ u v, ¬(H u v ∨ E u v) → w u v = 0) :
    ∀ u v, ¬H u v → w u v = 0 := by
  intro u v off
  obtain ⟨x,y,hxy,best⟩ := off_max (H := H) w off
  have zero : w x y = 0 := by
    by_cases e : E x y
    · rcases ok x y e with a | b
      · exact a.at_max (fun t => w t y) (fun i => cols i y)
          (fun t ht => best t y ht)
      · exact b.at_max (w x) (rows x)
          (fun t ht => best x t ht)
    exact data x y (not_or.mpr ⟨hxy,e⟩)
  have le : |w u v| ≤ |w x y| := best u v off
  rw [zero,abs_zero] at le
  exact abs_eq_zero.mp (le_antisymm le (abs_nonneg _))

end Erdos917
