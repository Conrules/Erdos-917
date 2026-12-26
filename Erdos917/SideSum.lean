import Erdos917.Lack
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Data.Real.Basic

/-!
# Reciprocal weights in a bipartite component

Inside a component the side counts stay fixed or exchange places.
Writing m for the size of the entire set and r,s for the side
sizes, the key numerical inequality follows by dropping the
nonnegative term (m - r - s) (r - s)².
-/

namespace Erdos917
open Finset SimpleGraph
open scoped Classical

variable {V : Type*} {G : SimpleGraph V} {A : Finset V} {x y : V} {f : V → Fin 5}

theorem side_eq (hy : y ∈ sameSide G A f x) :
    sameSide G A f y = sameSide G A f x ∧ otherSide G A f y = otherSide G A f x := by
  obtain ⟨h,eq⟩ := mem_filter.mp hy
  have ce := component_eq (mem_component.mp h).2
  unfold sameSide otherSide
  rw [ce,eq]
  exact ⟨rfl,rfl⟩

theorem BinaryOn.side_exchange (b : BinaryOn G A f) (hx : x ∈ A)
    (hy : y ∈ otherSide G A f x) :
    sameSide G A f y = otherSide G A f x ∧ otherSide G A f y = sameSide G A f x := by
  obtain ⟨h,ne⟩ := mem_filter.mp hy
  obtain ⟨P,small,mem⟩ := b.list
  obtain ⟨memY,path⟩ := mem_component.mp h
  have alt (z : V) (hz : z ∈ component G A x) : f z = f y ↔ f z ≠ f x :=
    ⟨fun eq eq' => ne (eq.symm.trans eq'),fun ne' =>
      same_alternative small (mem x hx) (mem z (mem_component.mp hz).1) (mem y memY)
        ne'.symm (Ne.symm ne)⟩
  unfold sameSide otherSide
  rw [← component_eq path]
  constructor
  · exact filter_congr alt
  · apply filter_congr
    intro z hz
    exact (not_congr (alt z hz)).trans not_not

theorem side_fractions {m r s : ℝ} (hm : 0 < m) (hr : 0 < r) (hs : 0 ≤ s)
    (bound : r + s ≤ m) :
    r / (m + r - s) + s / (m + s - r) ≤ (r + s) / m := by
  have hp : 0 < m + r - s := by linarith
  rcases hs.eq_or_lt with h | h
  · subst s
    rw [zero_div,add_zero,sub_zero,add_zero]
    exact div_le_div_of_nonneg_left hr.le hm (by linarith)
  have hp' : 0 < m + s - r := by linarith
  field_simp
  linarith only [mul_nonneg (sub_nonneg.mpr bound) (sq_nonneg (r - s))]

variable {d : V → ℕ}

private theorem over_side (T U : Finset V)
    (bound : T.card + U.card ≤ A.card)
    (point : ∀ y ∈ T, A.card + T.card ≤ d y + U.card) :
    ∑ y ∈ T, 1 / (d y : ℝ) ≤
      (T.card : ℝ) / (A.card + (T.card : ℝ) - U.card) := by
  rcases T.eq_empty_or_nonempty with rfl | hT
  · simp
  have h : 0 < (T.card : ℝ) := by exact_mod_cast card_pos.mpr hT
  have h' : (T.card : ℝ) + U.card ≤ A.card := by exact_mod_cast bound
  have pos : 0 < (A.card : ℝ) + T.card - U.card := by linarith
  calc
    _ ≤ ∑ _ ∈ T, 1 / ((A.card : ℝ) + T.card - U.card) := by
      apply sum_le_sum
      intro y hy
      have p : (A.card : ℝ) + T.card ≤ (d y : ℝ) + U.card := by
        exact_mod_cast point y hy
      exact one_div_le_one_div_of_le pos (by linarith)
    _ = _ := by rw [sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one]

/-- The contribution of a component is at most its share of the vertices. -/
theorem BinaryOn.component_bound (b : BinaryOn G A f) (hx : x ∈ A)
    (point : ∀ z ∈ A, A.card + (sameSide G A f z).card ≤ d z + (otherSide G A f z).card) :
    ∑ y ∈ component G A x, 1 / (d y : ℝ) ≤
      ((component G A x).card : ℝ) / A.card := by
  let R := sameSide G A f x
  let U := otherSide G A f x
  have hr : 0 < R.card := card_pos.mpr ⟨x,mem_filter.mpr ⟨component_self hx,rfl⟩⟩
  have size : R.card + U.card = (component G A x).card := side_sizes G A f x
  have bound : R.card + U.card ≤ A.card :=
    size.le.trans (card_le_card (filter_subset _ _))
  have left := over_side (d := d) R U bound fun y hy => by
    obtain ⟨r,u⟩ := side_eq hy
    have count := point y (mem_component.mp (mem_filter.mp hy).1).1
    rw [r,u] at count
    exact count
  have right := over_side (d := d) U R ((Nat.add_comm _ _).le.trans bound) fun y hy => by
    obtain ⟨r,u⟩ := b.side_exchange hx hy
    have count := point y (mem_component.mp (mem_filter.mp hy).1).1
    rw [r,u] at count
    exact count
  have split : (∑ y ∈ R, 1 / (d y : ℝ)) +
      (∑ y ∈ U, 1 / (d y : ℝ)) =
      ∑ y ∈ component G A x, 1 / (d y : ℝ) :=
    sum_filter_add_sum_filter_not _ _ _
  rw [← split,← size,Nat.cast_add]
  refine (add_le_add left right).trans (side_fractions ?_ ?_ (Nat.cast_nonneg _) ?_)
  · exact_mod_cast (show 0 < A.card from card_pos.mpr ⟨x,hx⟩)
  · exact_mod_cast hr
  · exact_mod_cast bound

end Erdos917
