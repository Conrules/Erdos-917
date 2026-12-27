import Erdos917.EdgePinCount
import Erdos917.Mass

/-!
# Common neighborhoods with a large cost deficit

The original graph is used throughout. A link of size h is
exceptional if the sum of the shifted missing degrees falls below
h squared by more than a fraction 1 / k of the squared order.
-/

namespace Erdos917.EdgeRows
open Finset SimpleGraph
open scoped Classical

variable {k : ℕ} {V : Type*} [Fintype V] {G : SimpleGraph V} {x y : V} {A : Finset V}

def Deficit (k : ℕ) (G : SimpleGraph V) (x y : V) : Prop :=
  (Fintype.card V : ℝ)^2 < k * (((link G x y).card : ℝ)^2 -
    ∑ z ∈ link G x y, cost G 4 z)

theorem link_symm (G : SimpleGraph V) (x y : V) : link G x y = link G y x := by
  ext
  simp [and_comm]

theorem Deficit.flip (h : Deficit k G x y) : Deficit k G y x := by
  unfold Deficit
  rw [link_symm G y x]
  exact h

theorem inside_lack (G : SimpleGraph V) (A : Finset V) :
    A.card ^ 2 ≤ (inside G A).card + ∑ x ∈ A, lack G x := by
  have eq : (inside G A).card = ∑ x ∈ A, (A.filter (G.Adj x)).card := by
    simp only [inside,card_filter,sum_product]
  rw [eq,← sum_add_distrib]
  calc
    _ = ∑ _x ∈ A, A.card := by rw [sum_const,smul_eq_mul,sq]
    _ ≤ _ := by
      refine sum_le_sum fun u _ => ?_
      have lo : (A.filter (fun v => ¬G.Adj u v)).card ≤ lack G u :=
        card_le_card (filter_subset_filter _ (subset_univ _))
      exact (card_filter_add_card_filter_not (s := A) (G.Adj u)).symm.le.trans
        (Nat.add_le_add_left lo _)

theorem Deficit.rich (h : Deficit k G x y) : Rich k G x y := by
  intro z
  let T := link G x y
  let U := T.erase z
  have fit : T.card ≤ U.card + 1 := by
    have := pred_card_le_card_erase (s := T) (a := z)
    unfold U
    omega
  have low : U.card ≤ T.card := card_le_card (erase_subset _ _)
  have pay : T.card ^ 2 ≤ (inside G U).card + (∑ v ∈ T, lack G v) + 2*T.card := by
    have sub : ∑ v ∈ U, lack G v ≤ ∑ v ∈ T, lack G v :=
      sum_le_sum_of_subset (erase_subset _ _)
    have loss : T.card^2 ≤ U.card^2 + 2*T.card := by
      have w := Nat.mul_le_mul_right (T.card+U.card) fit
      linarith only [w,low]
    linarith only [inside_lack G U,sub,loss]
  have pay' : (T.card : ℝ)^2 ≤ (inside G U).card +
      (∑ v ∈ T, (lack G v : ℝ)) + 2*T.card := by exact_mod_cast pay
  change (Fintype.card V : ℝ)^2 < k * ((T.card : ℝ)^2 - ∑ v ∈ T, cost G 4 v) at h
  simp only [cost,sum_add_distrib,sum_const,nsmul_eq_mul] at h
  have result : (Fintype.card V : ℝ)^2 ≤ k * (inside G U).card := by
    have bound : (T.card : ℝ)^2 - ((∑ v ∈ T, (lack G v : ℝ)) + T.card * 4) ≤ (inside G U).card :=
      by linarith only [pay',Nat.cast_nonneg (α := ℝ) T.card]
    exact h.le.trans (mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg _))
  exact_mod_cast result

theorem link_square (crit : EdgeCritical G 5) (off : TwoOff G x A) :
    (A.card : ℝ)^2 ≤ ∑ z ∈ A, cost G 4 z := by
  have point (z : V) : 2*(A.card : ℝ) ≤
      cost G 4 z + (A.card : ℝ)^2 * (1/((lack G z : ℝ)+2)) := by
    unfold cost
    field_simp
    linarith only [sq_nonneg ((A.card : ℝ) - (lack G z + 2 : ℝ)),
      Nat.cast_nonneg (α := ℝ) (lack G z)]
  have price := sum_le_sum (s := A) fun z _ => point z
  rw [sum_const,nsmul_eq_mul,sum_add_distrib,← mul_sum] at price
  linarith only [price,mul_le_mul_of_nonneg_left (off.reciprocal crit)
    (sq_nonneg (A.card : ℝ))]

theorem Deficit.gap (h : Deficit k G x y) (crit : EdgeCritical G 5)
    (sub : A ⊆ link G x y) (off : TwoOff G x A) :
    Fintype.card V ≤ 2*k * ((link G x y).card - A.card) := by
  have top := card_le_univ (link G x y)
  have sm := card_le_card sub
  have pay := (link_square crit off).trans (sum_le_sum_of_subset_of_nonneg sub
    fun z _ _ => (cost_pos G (by norm_num : (0 : ℝ) ≤ 4) z).le)
  have dif : (Fintype.card V : ℝ)^2 <
      k * (((link G x y).card : ℝ)^2 - (A.card : ℝ)^2) := by
    unfold Deficit at h
    exact lt_of_lt_of_le h (mul_le_mul_of_nonneg_left (sub_le_sub_left pay _) (Nat.cast_nonneg _))
  let n := Fintype.card V
  let b := (link G x y).card
  have dp : n^2 + k*A.card^2 < k*b^2 := by
    have : (n : ℝ)^2 + k*(A.card : ℝ)^2 < k*(b : ℝ)^2 := by
      unfold n b
      linarith only [dif]
    exact_mod_cast this
  have pos : 0 < n := by
    have : b ≤ n := top
    by_contra! bad
    have : b = 0 := by omega
    simp [this] at dp
  have bound : n^2 ≤ 2*k * (b-A.card) * n := by
    have eq : (b-A.card + A.card) = b := Nat.sub_add_cancel sm
    have w := Nat.mul_le_mul_left (b-A.card)
      (show b + A.card ≤ 2*n by change b ≤ n at top; change A.card ≤ b at sm; omega)
    have cancel : (b-A.card)*(b+A.card)+A.card^2=b^2 := by
      conv => rhs; rw [← eq]
      conv => lhs; lhs; rhs; lhs; rw [← eq]
      ring
    linarith only [dp,Nat.mul_le_mul_left k w,congrArg (fun x => k*x) cancel]
  rw [sq] at bound
  exact le_of_mul_le_mul_right bound pos

end Erdos917.EdgeRows
