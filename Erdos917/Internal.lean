import Erdos917.Triple

/-!
# Charging internal arcs to the degree excess

A uniform lower bound on the combined excess at the ends of an
internal edge can be summed over all ordered pairs of the shore.
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] (F : SimpleGraph V)

/-- Excess over a reference missing degree on a specified set. -/
noncomputable def extraCost (A : Finset V) (r : ℝ) :=
  ∑ x ∈ A, (cost F 4 x - r)

/-- Real count of the ordered edges with both ends in A. -/
noncomputable def internalArcs (A : Finset V) : ℝ :=
  (A.card : ℝ)^2 - holes F A A

theorem extraCost_eq (A : Finset V) (r : ℝ) :
    extraCost F A r = (∑ x ∈ A, cost F 4 x) - A.card * r := by
  rw [extraCost,sum_sub_distrib,sum_const,nsmul_eq_mul]

theorem charge_internal (A : Finset V) (r w : ℝ)
    (lower : ∀ x ∈ A, r ≤ cost F 4 x)
    (pay : ∀ x ∈ A, ∀ y ∈ A, F.Adj x y → w ≤ (cost F 4 x-r) + (cost F 4 y-r)) :
    w * internalArcs F A ≤ 2 * A.card * extraCost F A r := by
  let f (x : V) := cost F 4 x-r
  have pair (x : V) (hx : x ∈ A) (y : V) (hy : y ∈ A) :
      w - (if ¬F.Adj x y then 1 else 0 : ℝ) * w ≤ f x + f y := by
    by_cases e : F.Adj x y
    · rw [if_neg (not_not.mpr e),zero_mul,sub_zero]
      exact pay _ hx _ hy e
    rw [if_pos e,one_mul,sub_self]
    exact add_nonneg (sub_nonneg.mpr (lower x hx)) (sub_nonneg.mpr (lower y hy))
  have raw := sum_le_sum (s := A) fun x hx =>
    sum_le_sum (s := A) fun y hy => pair x hx y hy
  have count (x : V) :
      (∑ y ∈ A, if ¬F.Adj x y then 1 else 0 : ℝ) = lackIn F A x := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    rfl
  simp only [sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,
    ← sum_mul,count,← mul_sum,← Nat.cast_sum] at raw
  change w * ((A.card : ℝ)^2 - ((∑ x ∈ A, lackIn F A x : ℕ) : ℝ)) ≤
    2 * A.card * ∑ x ∈ A, f x
  linarith only [raw]

variable {F} {G : SimpleGraph V} {a b c : V}

theorem AnchorTriple.internal_payment (t : AnchorTriple F a b c) (crit : EdgeCritical G 5)
    (nar : Narrow G F) (le : F ≤ G)
    (minimum : ∀ z ∈ shore F a b c, cost F 4 a ≤ cost F 4 z)
    {d w : ℝ} (cap : cost F 4 a ≤ d)
    (hw : w ≤ 1.6*Fintype.card V-(cost F 4 a+cost F 4 b+cost F 4 c)-d) :
    w * internalArcs F (shore F a b c) ≤
      2*d * extraCost F (shore F a b c) (cost F 4 a) := by
  have sub : shore F a b c ⊆ absent F a :=
    fun _ hx => (mem_absent F).mpr ((mem_shore F).mp hx).2.1
  have size : ((shore F a b c).card : ℝ) ≤ lack F a := by
    exact_mod_cast (show (shore F a b c).card ≤ lack F a from card_le_card sub)
  have ds : ((shore F a b c).card : ℝ) ≤ d := by unfold cost at cap; linarith
  have non : 0 ≤ extraCost F (shore F a b c) (cost F 4 a) :=
    sum_nonneg fun z hz => sub_nonneg.mpr (minimum z hz)
  refine (charge_internal F _ _ _ minimum ?_).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ds (by norm_num)) non)
  intro x hx y hy xy
  linarith only [t.internal_cost crit nar le hx hy xy,cap,hw]

end Erdos917
