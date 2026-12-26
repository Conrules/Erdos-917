import Erdos917.Pivot
import Erdos917.Probe

/-!
# Extra missing pairs alongside a rank product

A designated point of a witness set can be used whenever every
point of that set misses the opposite vertex. Both shores can
recover entries simultaneously. None of the recovered entries
needs to be counted in the product of nullities.
-/

namespace Erdos917
open Finset Module
open scoped Classical

variable {X Y I J : Type*} [Fintype X] [Fintype Y] {P : I → Set X} {Q : J → Set Y}
    {H E : X → Y → Prop} {m : I → X → Prop} {n : J → Y → Prop}

theorem Certified.weighted_zero {x : X} {y : Y} (h : Certified H P Q x y)
    {r : I → X → ℚ} {s : J → Y → ℚ} (pr : ∀ i u, 0 < r i u) (ps : ∀ j v, 0 < s j v)
    (w : X → Y → ℚ)
    (rows : ∀ u j, ∑ v ∈ univ.filter (· ∈ Q j), s j v * w u v = 0)
    (cols : ∀ i v, ∑ u ∈ univ.filter (· ∈ P i), r i u * w u v = 0)
    (off : ∀ u v, ¬H u v → w u v = 0) : w x y = 0 := by
  obtain ⟨i,j,br⟩ := h
  let z (u : X) (v : Y) := r i u * (s j v * w u v)
  have a (u) : ∑ v ∈ univ.filter (· ∈ Q j), z u v = 0 := by
    unfold z
    rw [← mul_sum,rows,mul_zero]
  have b (v) : ∑ u ∈ univ.filter (· ∈ P i), z u v = 0 := by
    simp only [z,mul_left_comm _ (s j v),← mul_sum,cols,mul_zero]
  have eq := br.zero_flow z a b (fun u v no => by simp [z,off u v no])
  exact (mul_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left (pr i x).ne')).resolve_left (ps j y).ne'

theorem marked_product
    (cert : ∀ x y, H x y → Certified H P Q x y)
    (ok : ∀ x y, E x y → CanDrop H P m x y ∨ CanDrop (fun v u => H u v) Q n y x) :
    finrank ℚ (probeKer P (peak m)) * finrank ℚ (probeKer Q (peak n)) ≤
      missing (fun x y => H x y ∨ E x y) := by
  apply probe_product
  intro w rows cols data x y
  have off := recover_off ok w rows cols data
  by_cases h : H x y
  · exact (cert x y h).weighted_zero (peak_pos m) (peak_pos n) w rows cols off
  exact off x y h

theorem missing_split (sub : ∀ x y, E x y → ¬H x y) :
    missing (fun x y => H x y ∨ E x y) +
      (univ.filter (fun z : X × Y => E z.1 z.2)).card = missing H := by
  let T := univ.filter fun z : X × Y => ¬ H z.1 z.2
  let S := univ.filter fun z : X × Y => E z.1 z.2
  have le : S ⊆ T := by
    intro z hz
    exact mem_filter.mpr ⟨mem_univ _,sub _ _ (mem_filter.mp hz).2⟩
  have eq : univ.filter (fun z : X × Y => ¬(H z.1 z.2 ∨ E z.1 z.2)) = T \ S := by
    ext
    simp [T,S]
  unfold missing
  rw [Fintype.card_subtype,Fintype.card_subtype,eq]
  exact card_sdiff_add_card_eq_card le

theorem marked_holes [Fintype I] [Fintype J]
    (cert : ∀ x y, H x y → Certified H P Q x y)
    (ok : ∀ x y, E x y → CanDrop H P m x y ∨ CanDrop (fun v u => H u v) Q n y x) :
    (Fintype.card X - Fintype.card I) * (Fintype.card Y - Fintype.card J) +
      (univ.filter (fun z : X × Y => E z.1 z.2)).card ≤ missing H := by
  have off (x y) (h : E x y) : ¬H x y := (ok x y h).elim
    (fun l => l.missing) (fun r => r.missing)
  rw [← missing_split off]
  exact Nat.add_le_add_right
    ((Nat.mul_le_mul (probeKer.lower _ _) (probeKer.lower _ _)).trans (marked_product cert ok)) _

end Erdos917
