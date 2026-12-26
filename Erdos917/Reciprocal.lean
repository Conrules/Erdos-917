import Erdos917.SideSum
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# A reciprocal inequality without a bipartiteness hypothesis

First sum the component estimates when the whole set can use
two colors. In general, erase a point to achieve this. The bounds
for all erasures give the global estimate with a unit shift in
the denominator.
-/

namespace Erdos917
open Finset SimpleGraph
open scoped Classical

variable {V : Type*} {G : SimpleGraph V} {A : Finset V} {a x : V} {f : V → Fin 5}

theorem component_fiber (G : SimpleGraph V) (A : Finset V) (x : V) :
    A.filter (fun y => component G A y = component G A x) = component G A x := by
  ext y
  rw [mem_filter]
  constructor
  · rintro ⟨hy,eq⟩
    rw [← eq]
    exact component_self hy
  · intro h
    obtain ⟨hy,p⟩ := mem_component.mp h
    exact ⟨hy,(component_eq p).symm⟩

/-- Reciprocal weights corresponding to all one-point erasures. -/
theorem shift_reciprocals (A : Finset V) (d : V → ℝ) (pos : ∀ x ∈ A, 0 < d x)
    (off : ∀ x ∈ A, ∑ y ∈ A.erase x, 1 / d y ≤ 1) :
    ∑ x ∈ A, 1 / (d x + 1) ≤ 1 := by
  rcases A.eq_empty_or_nonempty with rfl | ne
  · simp
  let S := ∑ y ∈ A, 1 / d y
  have sp : 0 < S := sum_pos (fun x hx => one_div_pos.mpr (pos x hx)) ne
  have term (x : V) (hx : x ∈ A) : 1 / (d x + 1) * S ≤ 1 / d x := by
    have dp := pos x hx
    have below : S ≤ 1 + 1 / d x := by
      unfold S
      rw [← sum_erase_add _ _ hx]
      exact add_le_add_left (off x hx) _
    calc
      _ ≤ 1 / (d x + 1) * (1 + 1 / d x) :=
        mul_le_mul_of_nonneg_left below (by positivity)
      _ = _ := by field_simp
  apply le_of_mul_le_mul_right _ sp
  rw [one_mul,sum_mul]
  exact sum_le_sum term

theorem BinaryOn.reciprocal (b : BinaryOn G A f) {d : V → ℕ}
    (point : ∀ z ∈ A, A.card + (sameSide G A f z).card ≤ d z + (otherSide G A f z).card) :
    ∑ x ∈ A, 1 / (d x : ℝ) ≤ 1 := by
  rcases A.eq_empty_or_nonempty with rfl | ne
  · simp
  have pos : (A.card : ℝ) ≠ 0 := by exact_mod_cast ne.card_ne_zero
  have maps : ∀ y ∈ A, component G A y ∈ A.image (component G A) :=
    fun _ hy => mem_image_of_mem _ hy
  calc
    _ ≤ ∑ _ ∈ A, 1 / (A.card : ℝ) := by
      rw [← sum_fiberwise_of_maps_to maps,← sum_fiberwise_of_maps_to maps
        (fun _ => 1 / (A.card : ℝ))]
      apply sum_le_sum
      intro C hC
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hC
      rw [component_fiber G A x,sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one]
      exact b.component_bound hx point
    _ = 1 := by rw [sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one,div_self pos]

/-- A single choice of denominators can be used for all erasures. -/
theorem TwoOff.weighted (h : TwoOff G a A) (d : V → ℕ) (pos : ∀ x ∈ A, 0 < d x)
    (cost : ∀ B : Finset V, B ⊆ A → ∀ g, BinaryOn G B g →
      ∀ z ∈ B, B.card + (sameSide G B g z).card ≤ d z + (otherSide G B g z).card) :
    ∑ x ∈ A, 1 / ((d x : ℝ) + 1) ≤ 1 := by
  refine shift_reciprocals A (fun y => (d y : ℝ))
    (fun x hx => by exact_mod_cast pos x hx) ?_
  intro x hx
  obtain ⟨g,b⟩ := (h.erase hx).binary
  have sub : (↑(A.erase x) : Set V) ⊆ {u | u ∈ (A : Set V) ∧ u ≠ x} :=
    fun _ hy => ⟨(mem_erase.mp hy).2,(mem_erase.mp hy).1⟩
  exact (b.mono sub).reciprocal (cost _ (erase_subset _ _) g (b.mono sub))

variable [Fintype V]

theorem TwoOff.bipartite (h : TwoOff G a A) (crit : EdgeCritical G 5)
    (b : BinaryOn G A f) :
    ∑ x ∈ A, 1 / ((lack G x : ℝ) + 1) ≤ 1 := by
  simpa only [Nat.cast_add,Nat.cast_one] using
    b.reciprocal (d := fun x => lack G x + 1) (fun _ hx => h.side_bound crit b hx)

/-- The reciprocal bound includes the case of an odd cycle. -/
theorem TwoOff.reciprocal (h : TwoOff G a A) (crit : EdgeCritical G 5) :
    ∑ x ∈ A, 1 / ((lack G x : ℝ) + 2) ≤ 1 := by
  have upper := h.weighted (fun x => lack G x + 1) (fun _ _ => Nat.succ_pos _)
    (fun B hB g b _ hx => (h.mono (show (B : Set V) ⊆ A from hB)).side_bound crit b hx)
  simpa only [Nat.cast_add,Nat.cast_one,add_assoc,one_add_one_eq_two] using upper

end Erdos917
