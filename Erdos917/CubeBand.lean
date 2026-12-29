import Erdos917.CubeMoment
import Erdos917.CubeFit
import Mathlib.Order.Interval.Finset.Nat

/-!
# An explicit dimension bound for discarding the central band
-/

namespace Erdos917.TraceFit.Cube
open Finset
open scoped Classical

variable {D : Type*} [Fintype D] {k : ℕ} {f : ℕ → ℚ}

noncomputable def band (d L : ℕ) : Finset ℕ :=
  (range (d+1)).filter fun j => d < 2*j+L ∧ 2*j < d+L

theorem band_size (d L : ℕ) : (band d L).card ≤ L := by
  let a := (d+2-L)/2
  have sub : band d L ⊆ Ico a (a+L) := by
    intro n hn
    obtain ⟨_,p,q⟩ := mem_filter.mp hn
    rw [mem_Ico]
    unfold a
    omega
  exact (card_le_card sub).trans (by rw [Nat.card_Ico]; omega)

theorem gap {L : ℕ} {s : Finset D}
    (hs : s ∈ tail D (band (Fintype.card D) L)) :
    (L:ℚ)^2 ≤ ((Fintype.card D:ℚ)-2*s.card)^2 := by
  have h := (mem_filter.mp hs).2
  have t := card_le_univ s
  have a : s.card ∈ range (Fintype.card D+1) := mem_range.mpr (by omega)
  rcases le_or_gt (2*s.card+L) (Fintype.card D) with b|b
  · have u : 2*(s.card:ℚ)+L ≤ Fintype.card D := by exact_mod_cast b
    exact pow_le_pow_left₀ (by positivity) (by linarith only [u]) 2
  have b' : Fintype.card D+L ≤ 2*s.card :=
    le_of_not_gt fun c => h (mem_filter.mpr ⟨a,b,c⟩)
  have u : (Fintype.card D:ℚ)+L ≤ 2*s.card := by exact_mod_cast b'
  rw [← neg_sq ((Fintype.card D:ℚ)-2*s.card)]
  exact pow_le_pow_left₀ (by positivity) (by linarith only [u]) 2

theorem dimension (D : Type*) [Fintype D] (L : ℕ) :
    (tail D (band (Fintype.card D) L)).card * L^2 ≤
      Fintype.card D * 2^Fintype.card D := by
  let S := tail D (band (Fintype.card D) L)
  have bound : (S.card:ℚ)*L^2 ≤ (Fintype.card D:ℚ) * 2^Fintype.card D := by
    calc
      _ = ∑ _ ∈ S, (L:ℚ)^2 := by rw [sum_const,nsmul_eq_mul]
      _ ≤ ∑ s ∈ S, ((Fintype.card D:ℚ)-2*s.card)^2 := sum_le_sum fun _ h => gap h
      _ ≤ ∑ s : Finset D, ((Fintype.card D:ℚ)-2*s.card)^2 :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
      _ = _ := moment D
  exact_mod_cast bound


end Erdos917.TraceFit.Cube
