import Erdos917.Independent
import Mathlib.Tactic.GCongr

/-!
# Uniform small-error bounds

For any fixed tolerance, a sufficiently small ratio of induced matching
size to vertex count makes the error in the rectangle bound at most
that tolerance times the square of the vertex count. No lower bound on
the sizes of the shores is required.
-/

namespace Erdos917
open SimpleGraph
open scoped Classical

/-- A uniform estimate for the two sources of error, with an additional
allowance for uncovered edges. Only the tolerance determines `δ` and
the list length `k`. -/
theorem smallAllowance {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ k : ℕ, 0 < k ∧ ∀ a b n m u v : ℕ,
      a ≤ n → b ≤ n →
      (m : ℝ) ≤ δ * n ^ 2 → (u : ℝ) ≤ δ * n → (v : ℝ) ≤ δ * n →
      allowance a b m u v k ≤ ε * n ^ 2 := by
  obtain ⟨k,hk⟩ := exists_nat_gt (4 / ε)
  have pos : 0 < (k : ℝ) := lt_trans (by positivity) hk
  let δ := ε / (2 * (1 + 4 * k))
  have hd : 0 < δ := by unfold δ; positivity
  refine ⟨δ,hd,k,by exact_mod_cast pos,?_⟩
  intro a b n m u v ha hb hm hu hv
  have ha' : (a : ℝ) ≤ n := by exact_mod_cast ha
  have hb' : (b : ℝ) ≤ n := by exact_mod_cast hb
  have err : 2 / (k : ℝ) ≤ ε / 2 := by
    rw [div_le_iff₀ pos]
    linarith [(div_lt_iff₀ he).mp hk]
  have bal : (1 + 4 * k) * δ = ε / 2 := by
    unfold δ
    field_simp
  unfold allowance
  calc
    _ ≤ δ * n ^ 2 + (2 * k * (δ * n) * n + (n : ℝ) * (2 * k * (δ * n))) +
        2 * (n : ℝ) * n / k := by
      gcongr
    _ = ((1 + 4 * k) * δ + 2 / (k : ℝ)) * n ^ 2 := by ring
    _ ≤ ε * n ^ 2 := mul_le_mul_of_nonneg_right (by linarith only [err,bal]) (sq_nonneg _)

/-- Uniform form of the asymptotic bound for independent anchored shores.
In particular, sublinear induced matching number gives an error of
order `o(n²)` uniformly over all eligible anchor triangles and shores. -/
theorem smallMatchingRectangles {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {V : Type*} [Fintype V] {G : SimpleGraph V},
      EdgeCritical G 5 → ∀ {m : ℕ}, MatchingBound G m →
      (m : ℝ) ≤ δ * Fintype.card V →
      ∀ {a b c : V} {U W : Set V}, Anchors G a b c U W →
        (∀ u ∈ U, ∀ v ∈ U, ¬ G.Adj u v) → (∀ u ∈ W, ∀ v ∈ W, ¬ G.Adj u v) →
        capacity (Fintype.card U) (Fintype.card (blockers G a U)) *
          capacity (Fintype.card W) (Fintype.card (blockers G b W)) ≤
        missing (across G U W) + ε * (Fintype.card V : ℝ) ^ 2 := by
  obtain ⟨δ,hd,k,hk,err⟩ := smallAllowance he
  refine ⟨δ/5,by positivity,?_⟩
  intro V _ G crit m hm hm' a b c U W h hu hw
  have sm : ((5*m : ℕ) : ℝ) ≤ δ * Fintype.card V := by
    push_cast
    linarith
  have sub (S : Set V) : Fintype.card S ≤ Fintype.card V :=
    Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  exact (h.independentRectangle crit hu hw hm hk).trans
    (add_le_add_right (err _ _ _ 0 _ _ (sub U) (sub W) (by simp; positivity) sm sm) _)

end Erdos917
