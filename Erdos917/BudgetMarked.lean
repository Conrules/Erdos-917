import Erdos917.BudgetLines
import Erdos917.Marked

/-!
# Weighted recovery from a mixture of single equations and bridge cuts
-/

namespace Erdos917.Budget
open SimpleGraph Finset
open scoped Classical

variable {X Y I J : Type*} [Fintype X] {P : I → Set X} {Q : J → Set Y}
    {H E : X → Y → Prop} {m : I → X → Prop} {n : J → Y → Prop} {x : X} {y : Y}

theorem Single.weighted (h : Single H P x y)
    {r : I → X → ℚ} (pr : ∀ i u, 0 < r i u)
    (w : X → Y → ℚ)
    (cols : ∀ i v, ∑ u ∈ univ.filter (· ∈ P i), r i u * w u v = 0)
    (off : ∀ u v, ¬H u v → w u v = 0) : w x y = 0 := by
  obtain ⟨i,hx,only⟩ := h
  have e := cols i y
  rw [sum_eq_single_of_mem x (mem_filter.mpr ⟨mem_univ _,hx⟩) (fun u hu ne =>
    by rw [off u y (only u (mem_filter.mp hu).2 ne),mul_zero])] at e
  exact (mul_eq_zero.mp e).resolve_left (pr i x).ne'

variable [Fintype Y]

theorem Test.weighted (h : Test H P Q x y)
    {r : I → X → ℚ} {s : J → Y → ℚ} (pr : ∀ i u, 0 < r i u) (ps : ∀ j v, 0 < s j v)
    (w : X → Y → ℚ)
    (rows : ∀ u j, ∑ v ∈ univ.filter (· ∈ Q j), s j v * w u v = 0)
    (cols : ∀ i v, ∑ u ∈ univ.filter (· ∈ P i), r i u * w u v = 0)
    (off : ∀ u v, ¬H u v → w u v = 0) : w x y = 0 := by
  rcases h with br|left|right
  · exact br.weighted_zero pr ps w rows cols off
  · exact left.weighted pr w cols off
  · exact right.weighted ps (fun v u => w u v) (fun j u => rows u j) (fun v u => off u v)

theorem marked [Fintype I] [Fintype J]
    (cert : ∀ x y, H x y → Test H P Q x y)
    (ok : ∀ x y, E x y → CanDrop H P m x y ∨ CanDrop (fun v u => H u v) Q n y x) :
    (Fintype.card X - Fintype.card I) * (Fintype.card Y - Fintype.card J) ≤
      missing (fun x y => H x y ∨ E x y) := by
  refine (Nat.mul_le_mul (probeKer.lower P (peak m)) (probeKer.lower Q (peak n))).trans ?_
  apply probe_product
  intro w rows cols data x y
  have off := recover_off ok w rows cols data
  by_cases h : H x y
  · exact (cert x y h).weighted (peak_pos m) (peak_pos n) w rows cols off
  exact off x y h

end Erdos917.Budget
