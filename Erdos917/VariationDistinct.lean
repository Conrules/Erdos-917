import Erdos917.VariationLinks
import Erdos917.SelectorScale

/-!
# Removing all repeated rows from the ordered triangle count
-/

namespace Erdos917.Variation
open Finset SimpleGraph
open scoped Classical

noncomputable section

open Charge Draw Real
open Selector (Spot row link copies flagged trim mem_link trim_sub weight)

variable {V I : Type*} [Fintype V] {A N : V → Finset V} {R : V → V → Finset V}
  {k L H q n s v m : ℝ} {x y z : V} {t : ℕ} {f : I → V} {W : Finset V}
  {sym : ∀ x z, R x z = R z x}

def pages (A : V → Finset V) (R : V → V → Finset V) (u x y : V) : Finset V :=
  (link A R u x ∩ link A R u y) \ {x,y}

def books (A : V → Finset V) (R : V → V → Finset V) (u x : V) : Finset V :=
  (link A R u x).erase x

def genuine (A : V → Finset V) (R : V → V → Finset V) (u : V) : ℝ :=
  ∑ x, ∑ y ∈ books A R u x, ((pages A R u x y).card:ℝ)

theorem pages_card (A : V → Finset V) (R : V → V → Finset V) (u x y : V) :
    ((link A R u x ∩ link A R u y).card:ℝ) ≤ (pages A R u x y).card+2 := by
  have two : (#{x,y} : ℕ) ≤ 2 :=
    (card_insert_le x {y}).trans (by simp)
  let D := link A R u x ∩ link A R u y
  have sub : D ⊆ pages A R u x y ∪ {x,y} := by
    intro z hz
    by_cases h : z ∈ ({x,y} : Finset V)
    · exact mem_union_right _ h
    exact mem_union_left _ (mem_sdiff.mpr ⟨hz,h⟩)
  have ub : D.card ≤ (pages A R u x y).card + 2 :=
    (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left two _))
  exact_mod_cast ub

theorem local_triangles (A : V → Finset V) (R : V → V → Finset V) (u x : V) :
    (∑ y, ∑ z, triCell A R u x y z) =
    ∑ y ∈ link A R u x, ((link A R u x ∩ link A R u y).card:ℝ) := by
  conv_rhs =>
    arg 1
    rw [show link A R u x = univ.filter (fun y => y ∈ link A R u x) by ext; simp]
  rw [sum_filter]
  refine sum_congr rfl fun y _ => ?_
  by_cases h : y ∈ link A R u x
  · simp [triCell,h,← mem_inter]
  simp [triCell,h]

theorem local_genuine (A : V → Finset V) (R : V → V → Finset V) (u x : V) :
    (∑ y, ∑ z, triCell A R u x y z) ≤
      (∑ y ∈ books A R u x, ((pages A R u x y).card:ℝ))+3*(link A R u x).card := by
  rw [local_triangles]
  let cost (y : V) := ((link A R u x ∩ link A R u y).card:ℝ)
  have b := sum_le_sum (s:=books A R u x) fun y _ => pages_card A R u x y
  rw [sum_add_distrib,sum_const,nsmul_eq_mul] at b
  have n : ((books A R u x).card:ℝ) ≤ (link A R u x).card :=
    Nat.cast_le.mpr (card_le_card (erase_subset _ _))
  change (∑ y ∈ link A R u x, cost y) ≤ _
  change (∑ y ∈ books A R u x, cost y) ≤ _ at b
  unfold books at *
  by_cases hx : x ∈ link A R u x
  · rw [← add_sum_erase _ _ hx]
    have a : cost x = ((link A R u x).card:ℝ) := by simp [cost]
    linarith only [a,b,n]
  rw [erase_eq_of_notMem hx] at b ⊢
  linarith only [b,Nat.cast_nonneg (α:=ℝ) (link A R u x).card]

theorem genuine_bound (hL : 1 ≤ L) (hk : 1 ≤ k) (N : V → Finset V)
    (R : V → V → Finset V) (u : V) :
    trianglesAt (trim N R L k) R u ≤ genuine (trim N R L k) R u+6*L*k*Fintype.card V := by
  have e (x : V) := (local_genuine (trim N R L k) R u x).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (Selector.link_bound N R hL hk u x) (by norm_num)))
  have f := sum_le_sum (s:=univ) fun x _ => e x
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,card_univ] at f
  unfold genuine trianglesAt
  linarith only [f]

end

end Erdos917.Variation
