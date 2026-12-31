import Erdos917.SelectorGraph
import Erdos917.SelectorWedge

/-!
# Bounding mixed triangles in the graph of copies
-/

namespace Erdos917.Selector
open Finset SimpleGraph
open scoped Classical

noncomputable section

open Charge

variable {V I : Type*} [Fintype V] [LinearOrder I] {A N : V → Finset V}
  {R : V → V → Finset V} {f : I → V} {W : Finset V} {m : ℝ}
  {sym : ∀ x z, R x z = R z x} [Fintype I]

omit [LinearOrder I] [Fintype I] in
theorem once {u v w : I} (h : ¬(u = v ∧ u = w)) :
    (u ≠ v ∧ u ≠ w) ∨ (v ≠ w ∧ v ≠ u) ∨ (w ≠ u ∧ w ≠ v) := by
  by_cases e : u = v
  · subst v
    exact Or.inr (Or.inr ⟨fun a => h ⟨rfl,a.symm⟩,fun a => h ⟨rfl,a.symm⟩⟩)
  by_cases g : u = w
  · subst w
    exact Or.inr (Or.inl ⟨Ne.symm e,Ne.symm e⟩)
  exact Or.inl ⟨e,g⟩

theorem cover (A : V → Finset V) (sym : ∀ x z, R x z = R z x)
    (f : I → V) (p q r : Spot I W) :
    (if (copies A sym f W).mixed p q r then (1:ℝ) else 0) ≤
      wedge A R f (row r) (row p) (row q) +
      wedge A R f (row q) (row r) (row p) +
      wedge A R f (row p) (row q) (row r) := by
  have u := wedge_nonneg A R f (row r) (row p) (row q)
  have v := wedge_nonneg A R f (row q) (row r) (row p)
  have w := wedge_nonneg A R f (row p) (row q) (row r)
  split
  next h =>
    obtain ⟨pq,pr,qr,ne⟩ := h
    have a := flagged pq
    have b := flagged pr
    have c := flagged qr
    rcases once ne with ⟨ab,ac⟩|⟨bc,ba⟩|⟨ca,cb⟩
    · exact le_add_of_le_of_nonneg
        (le_add_of_le_of_nonneg (wedge_pos ab ac (link_sym sym b) (link_sym sym c) a) v) w
    · exact le_add_of_le_of_nonneg
        (le_add_of_nonneg_of_le u (wedge_pos bc ba c (link_sym sym a) (link_sym sym b))) w
    exact le_add_of_nonneg_of_le (add_nonneg u v) (wedge_pos ca cb a b c)
  exact add_nonneg (add_nonneg u v) w

omit [LinearOrder I] in
theorem row_sum (I : Type*) [Fintype I] (W : Finset V) (g : V → ℝ) (nn : ∀ x, 0 ≤ g x) :
    (∑ p : Spot I W, g (row p)) ≤ (Fintype.card I:ℝ)*∑ x, g x := by
  rw [Fintype.sum_prod_type]
  simp only [row,sum_coe_sort W g,sum_const,nsmul_eq_mul,card_univ]
  exact mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg (subset_univ W) (fun x _ _ => nn x)) (Nat.cast_nonneg _)

omit [LinearOrder I] in
theorem row_cube (I : Type*) [Fintype I] (W : Finset V) (g : V → V → V → ℝ)
    (nn : ∀ z x y, 0 ≤ g z x y) :
    (∑ p : Spot I W, ∑ q : Spot I W, ∑ r : Spot I W, g (row p) (row q) (row r)) ≤
      (Fintype.card I:ℝ)^3*∑ z, ∑ x, ∑ y, g z x y := by
  let H (x y : V) := ∑ z, g x y z
  have h (x y : V) : 0 ≤ H x y := sum_nonneg (fun z _ => nn x y z)
  let J (x : V) := ∑ y, H x y
  have j (x : V) : 0 ≤ J x := sum_nonneg (fun y _ => h x y)
  have a (p : Spot I W) :
      (∑ q : Spot I W, ∑ r : Spot I W, g (row p) (row q) (row r)) ≤
      (Fintype.card I:ℝ)^2*J (row p) := by
    have e := sum_le_sum (s:=univ) (fun (q : Spot I W) _ =>
      row_sum I W (g (row p) (row q)) (nn (row p) (row q)))
    rw [← mul_sum] at e
    refine e.trans ?_
    rw [sq,mul_assoc]
    exact mul_le_mul_of_nonneg_left (row_sum I W (H (row p)) (h (row p))) (Nat.cast_nonneg _)
  have e := sum_le_sum (s:=univ) (fun p _ => a p)
  rw [← mul_sum] at e
  refine e.trans ?_
  rw [pow_succ _ 2,mul_assoc]
  exact mul_le_mul_of_nonneg_left (row_sum I W J j) (sq_nonneg _)

theorem cycle_sum (g : V → V → V → ℝ) :
    (∑ p, ∑ q, ∑ r, g r p q) = ∑ p, ∑ q, ∑ r, g p q r := by
  rw [sum_comm (f:=fun r p => ∑ q, g r p q)]
  exact sum_congr rfl fun p _ => sum_comm

theorem mixed_bound (A : V → Finset V) (sym : ∀ x z, R x z = R z x)
    (f : I → V) (W : Finset V) :
    (copies A sym f W).exceptions ≤ 3*(Fintype.card I:ℝ)^3*wedges A R f := by
  let g (p q r : Spot I W) := wedge A R f (row p) (row q) (row r)
  have total := sum_le_sum (s:=univ) fun (p : Spot I W) _ =>
    sum_le_sum (s:=univ) fun q _ => sum_le_sum (s:=univ) fun r _ => cover A sym f p q r
  simp only [sum_add_distrib] at total
  have one := cycle_sum g
  have two := cycle_sum (fun p q r => g r p q)
  have upper := row_cube I W (wedge A R f) (wedge_nonneg A R f)
  unfold g at one two
  unfold Network.exceptions wedges
  linarith only [total,one,two,upper]

end

end Erdos917.Selector
