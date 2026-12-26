import Erdos917.NarrowTrim

/-!
# Keeping all frequent colors in the first relation

If fewer than k incidences in a row have been marked, every
color of frequency at least k has a representative in that row.
At a center with at least three frequent colors, avoiding one
non-conflict color then determines the frequent colors exactly.
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {x y : V} {k : ℕ}

noncomputable def markedRow (B : Finset (V × V)) (x : V) :=
  univ.filter fun y => (x,y) ∈ B

noncomputable def overmarked (B : Finset (V × V)) (k : ℕ) :=
  univ.filter fun x => k ≤ (markedRow B x).card

theorem wide_rows_bound (B : Finset (V × V)) (k : ℕ) :
    k * (overmarked B k).card ≤ B.card := by
  have count : (∑ x : V, (markedRow B x).card) = B.card := by
    simp only [markedRow,card_filter,← Fintype.sum_prod_type']
    simp
  calc
    _ = ∑ _x ∈ overmarked B k, k := by rw [sum_const,smul_eq_mul,mul_comm]
    _ ≤ ∑ x ∈ overmarked B k, (markedRow B x).card :=
      sum_le_sum fun _ hx => (mem_filter.mp hx).2
    _ ≤ _ := (sum_le_sum_of_subset (subset_univ _)).trans_eq count

theorem few_wide (B : Finset (V × V)) {δ : ℝ} (hd : 0 < δ)
    (hk : δ * Fintype.card V ≤ k) (hb : (B.card : ℝ) ≤ δ^2 * Fintype.card V ^ 2) :
    (((overmarked B k) ×ˢ (univ : Finset V)).card : ℝ) ≤ δ * Fintype.card V ^ 2 := by
  have cnt : (k : ℝ) * (overmarked B k).card ≤ B.card := by exact_mod_cast wide_rows_bound B k
  rw [card_product,card_univ,Nat.cast_mul]
  apply le_of_mul_le_mul_left _ hd
  linarith only [hb,cnt,mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg (α := ℝ) (overmarked B k).card)]

theorem heavy_exact (B : Finset (V × V)) (light : x ∉ overmarked B k)
    {f : V → Fin 5} (same : f x = f y) (big : 2 < (heavy G x f k).card)
    {d : Fin 5} (diff : d ≠ f x)
    (avoid : ∀ p, G.Adj x p ∧ (x,p) ∉ B → p ≠ y → f p ≠ d) :
    heavy G x f k = univ \ ({d,f x} : Finset (Fin 5)) := by
  have small : (markedRow B x).card < k := lt_of_not_ge fun le =>
    light (mem_filter.mpr ⟨mem_univ _,le⟩)
  have no : d ∉ heavy G x f k := by
    intro hd
    have sub : shade G x f d ⊆ markedRow B x := by
      intro p hp
      obtain ⟨adj,eq⟩ := (mem_filter.mp hp).2
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      by_contra h
      exact avoid p ⟨adj,h⟩ (fun e => diff (eq.symm.trans ((congrArg f e).trans same.symm))) eq
    exact (not_le.mpr small) (((mem_filter.mp hd).2.2).trans (card_le_card sub))
  apply eq_of_subset_of_card_le
  · intro z hz
    have ne : z ≠ d := fun eq => no (eq ▸ hz)
    simp [ne,(mem_filter.mp hz).2.1]
  rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,
    card_pair diff]
  omega

end Erdos917
