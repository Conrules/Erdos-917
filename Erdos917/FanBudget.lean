import Erdos917.FanUnion

/-!
# Two necessary tests for an edge in a neighborhood
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {a b c x y : V}
    {A B C D Q P W R I J : Finset V} {i j k : ℕ} {Z H T L M s t α β r w d u : ℝ}

theorem AnchorTriple.fan_budget {p : V → ℝ} (tr : AnchorTriple F a b c)
    (crit : EdgeCritical G 5) (scr : Screened G F)
    (miss : ∀ z ∈ B, z ≠ b ∧ ¬F.Adj b z) (data : ShoreData G F b B j i k)
    (pos : ∀ x ∈ outNbr F b, 0 ≤ p x)
    (charge : ∀ x ∈ outNbr F b, ∀ y ∈ outNbr F b, G.Adj x y →
      (F.Adj a x ∧ F.Adj a y) ∨ (F.Adj c x ∧ F.Adj c y) → 1 ≤ p x+p y)
    (high : ∀ x ∈ common3 F a b c, 4 ≤ p x)
    (amt : ∑ x ∈ outNbr F b, p x ≤ H) :
    let z := (lackIn F B a:ℝ)+lackIn F B c
    let L := 4*(Fintype.card V+2:ℝ)-4*cost F 4 b-3*(cost F 4 a+cost F 4 c)
    let Z := max 0 (2*(B.card:ℝ)-cost F 4 b-j-2*z)
    (L-H+2*z)*Z ≤ (holes F (outNbr F b) B:ℝ) := by
  intro z L Z
  obtain ⟨_,I,J,stable,stable',lim⟩ := tr.fan_rank crit scr miss data
  have pay := (tr.fan_pay crit scr stable stable' pos charge high).trans amt
  have nz : 0 ≤ Z := le_max_left _ _
  apply le_trans _ lim
  apply mul_le_mul_of_nonneg_right _ nz
  unfold L z
  linarith only [pay]

/-- Interpolating the two endpoints suffices by concavity. -/
theorem fan_endpoints {z : ℝ} (lo : 0 ≤ z) (hi : z ≤ t)
    (left : M < L*Z) (right : M < (L+2*t)*(Z-2*t)) :
    M < (L+2*z)*(Z-2*z) := by
  rcases lo.eq_or_lt with eq|lt
  · rw [← eq]
    simpa using left
  have uq : M*t < (L+2*z)*(Z-2*z)*t := by
    linarith only [mul_le_mul_of_nonneg_right left.le (sub_nonneg.mpr hi),
      mul_lt_mul_of_pos_right right lt,
      mul_nonneg (mul_nonneg lo (sub_nonneg.mpr hi)) (lt.le.trans hi)]
  exact lt_of_mul_lt_mul_right uq (lt.le.trans hi)

/-- The discount may be supplied by any upper bound for the two
matching charges and four times the common-neighbor count. -/
theorem fan_excludes {z A B E : ℝ} (lo : 0 ≤ z) (hi : z ≤ t)
    (base : L ≤ A) (cap : M ≤ E)
    (neg : 0 ≤ L) (left : E < L*B) (right : E < (L+2*t)*(B-2*t))
    (bill : (A+2*z)*max 0 (B-2*z) ≤ M) : False := by
  have raw := fan_endpoints lo hi left right
  have non : 0 ≤ L+2*z := add_nonneg neg (by positivity)
  exact (not_lt.mpr ((mul_le_mul_of_nonneg_left (le_max_right _ _) non).trans
    ((mul_le_mul_of_nonneg_right (add_le_add_left base _) (le_max_left _ _)).trans
      (bill.trans cap)))) raw

end Erdos917
