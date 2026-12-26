import Erdos917.Pinning
import Erdos917.Trim

/-!
# Counting exceptional oriented edges

For fixed second endpoint, count triples in two orders. An exceptional
first endpoint supplies many triples. For any fixed triple, all its
possible first endpoints together have private witnesses.
-/

namespace Erdos917
open Finset SimpleGraph
open scoped Classical

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {D : V → V → Prop}
    {b k : ℕ}

/-- The number of removed incidences controls the number of private
points in the residual relation. -/
def PrivateBudget (G : SimpleGraph V) (D : V → V → Prop) (b : ℕ) : Prop :=
  ∀ S : Finset V, PrivateIn G.Adj D S → Fintype.card V * S.card ≤ b

/-- The exceptional targets before symmetrizing. -/
noncomputable def exceptions (G : SimpleGraph V) (D : V → V → Prop) (k : ℕ) :=
  univ.filter fun e : V × V => Exceptional G D k e.1 e.2

private theorem count_one_end (crit : EdgeCritical G 5) (budget : PrivateBudget G D b)
    (y : V) (k : ℕ) :
    Fintype.card V * k ^ 3 * (univ.filter fun x => Exceptional G D k x y).card ≤
      Fintype.card V ^ 3 * b := by
  let X := univ.filter fun x => Exceptional G D k x y
  let U (t : V × V × V) := X.filter fun x => pin G D x y t
  have bound (t : V × V × V) : Fintype.card V * (U t).card ≤ b := by
    apply budget
    intro x hx
    obtain ⟨_,p,dp,hp⟩ := (mem_filter.mp hx).2
    exact ⟨p,dp,fun z hz => hp z (mem_filter.mp hz).2.1⟩
  have eq : (∑ x ∈ X, (univ.filter (pin G D x y)).card) = ∑ t, (U t).card := by
    simp only [U, card_filter]
    rw [sum_comm]
  calc
    _ = Fintype.card V * ∑ _x ∈ X, k ^ 3 := by
      rw [sum_const,smul_eq_mul]
      unfold X
      ac_rfl
    _ ≤ Fintype.card V * ∑ x ∈ X, (univ.filter (pin G D x y)).card :=
      Nat.mul_le_mul_left _ (sum_le_sum fun x hx =>
        Exceptional.pins crit (mem_filter.mp hx).2)
    _ = ∑ t, Fintype.card V * (U t).card := by rw [eq,mul_sum]
    _ ≤ ∑ _t : V × V × V, b := sum_le_sum fun t _ => bound t
    _ = _ := by simp only [sum_const,card_univ,Fintype.card_prod,smul_eq_mul]; ring

theorem countExceptions (crit : EdgeCritical G 5) (budget : PrivateBudget G D b) (k : ℕ) :
    k ^ 3 * (exceptions G D k).card ≤ Fintype.card V ^ 3 * b := by
  by_cases h : Fintype.card V = 0
  · have le := card_le_univ (exceptions G D k)
    rw [Fintype.card_prod,h] at le
    simp [show (exceptions G D k).card = 0 by omega]
  have total := sum_le_sum (s := univ) fun y _ => count_one_end crit budget y k
  have count : (exceptions G D k).card =
      ∑ y, (univ.filter fun x => Exceptional G D k x y).card := by
    simp only [exceptions, card_filter, Fintype.sum_prod_type]
    rw [sum_comm]
  rw [← mul_sum, ← count, sum_const, card_univ, smul_eq_mul, mul_assoc] at total
  exact Nat.le_of_mul_le_mul_left total (Nat.pos_of_ne_zero h)

/-- A linear threshold makes the exceptional set quadratically small
whenever the initial removal budget is sufficiently small. -/
theorem fewExceptions (crit : EdgeCritical G 5) (budget : PrivateBudget G D b)
    {δ : ℝ} (hd : 0 < δ) (hk : δ * Fintype.card V ≤ k)
    (hb : (b : ℝ) ≤ δ ^ 4 * Fintype.card V ^ 2) :
    ((exceptions G D k).card : ℝ) ≤ δ * Fintype.card V ^ 2 := by
  by_cases h : Fintype.card V = 0
  · have le := card_le_univ (exceptions G D k)
    rw [Fintype.card_prod,h] at le
    simp [show (exceptions G D k).card = 0 by omega,h]
  let n : ℝ := Fintype.card V
  have pos : 0 < n := by unfold n; positivity
  have cnt : (k : ℝ) ^ 3 * (exceptions G D k).card ≤ n ^ 3 * b := by
    unfold n
    exact_mod_cast countExceptions crit budget k
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (δ * n) ^ 3)
  calc
    _ ≤ (k : ℝ) ^ 3 * (exceptions G D k).card :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hk 3) (Nat.cast_nonneg _)
    _ ≤ n ^ 3 * (δ ^ 4 * n ^ 2) := cnt.trans (mul_le_mul_of_nonneg_left hb (by positivity))
    _ = _ := by unfold n; ring

end Erdos917
