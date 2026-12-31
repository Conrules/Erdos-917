import Erdos917.ProfileIncidence

/-!
# A frequency threshold with an explicit rounding allowance
-/

namespace Erdos917.Profile
open Finset
open scoped Classical

variable {V : Type*} {U K : Finset V} {F : V → ℝ} {l : ℝ}

/-- The size of the selected set determines its own threshold.
An unselected point has at most one additional unit of frequency. -/
structure FrequencyCut (U K : Finset V) (F : V → ℝ) (l : ℝ) : Prop where
  sub : K ⊆ U
  high : ∀ v ∈ K, l+K.card ≤ F v
  low : ∀ v ∈ U \ K, F v < l+K.card+1

theorem frequency_cut (U : Finset V) (F : V → ℝ) (l : ℝ) :
    ∃ K, FrequencyCut U K F l := by
  let above (k : ℕ) := U.filter (fun v => l+k ≤ F v)
  let D := (range (U.card+1)).filter (fun k => k ≤ (above k).card)
  have zero : 0 ∈ D := mem_filter.mpr ⟨mem_range.mpr (Nat.succ_pos _),Nat.zero_le _⟩
  obtain ⟨k,good,best⟩ := D.exists_max_image id ⟨0,zero⟩
  have a : (above (k+1)).card ≤ k := by
    by_contra! lt
    have cap : (above (k+1)).card ≤ U.card := card_le_card (filter_subset _ _)
    have next : k+1 ∈ D :=
      mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (lt.trans_le cap)),lt⟩
    exact Nat.not_succ_le_self k (best (k+1) next)
  have sub : above (k+1) ⊆ above k := by
    intro v hv
    obtain ⟨vm,high⟩ := mem_filter.mp hv
    exact mem_filter.mpr ⟨vm,(add_le_add_right (Nat.cast_le.mpr (Nat.le_succ k)) l).trans high⟩
  obtain ⟨K,low,high,size⟩ := exists_subsuperset_card_eq sub a (mem_filter.mp good).2
  refine ⟨K,high.trans (filter_subset _ _),?_,?_⟩
  · intro v m
    rw [size]
    exact (mem_filter.mp (high m)).2
  · intro v m
    obtain ⟨vm,ne⟩ := mem_sdiff.mp m
    rw [size]
    by_contra! large
    exact ne (low (mem_filter.mpr ⟨vm,by rw [Nat.cast_add,Nat.cast_one,← add_assoc]; exact large⟩))

theorem FrequencyCut.remainder (c : FrequencyCut U K F l) :
    (∑ v ∈ U \ K, F v) ≤ ((U.card:ℝ)-K.card)*(l+K.card+1) := by
  have e := sum_le_sum (s := U \ K) (fun v hv => (c.low v hv).le)
  rw [sum_const,nsmul_eq_mul,card_sdiff_of_subset c.sub,Nat.cast_sub (card_le_card c.sub)] at e
  exact e

theorem FrequencyCut.quadratic (c : FrequencyCut U K F l) :
    4*(∑ v ∈ U \ K, F v) ≤ ((U.card:ℝ)+l+1)^2 := by
  linarith only [c.remainder,sq_nonneg ((U.card:ℝ)-2*K.card-l-1)]

theorem FrequencyCut.linear (c : FrequencyCut U K F l) (short : (U.card:ℝ) ≤ l+1) :
    (∑ v ∈ U \ K, F v) ≤ U.card*(l+1) := by
  linarith only [c.remainder,mul_le_mul_of_nonneg_left short (Nat.cast_nonneg K.card),
    sq_nonneg (K.card:ℝ)]

end Erdos917.Profile
