import Erdos917.SampleTouches

/-!
# Separate row and column bounds in a test of two sampled vertices
-/

namespace Erdos917.Sample
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {v : Fin 4 → V}
    {x y z p q u t : V} {i j k : Fin 4} {H : ℕ} {w : V → V → ℕ}

/-- Use weight one at a binary list and three at longer lists.
On a singleton the smaller coefficient is sufficient. -/
noncomputable def observedCost (F : SimpleGraph V) (v : Fin 4 → V) (z t u : V) : ℕ :=
  if 3 ≤ (labels F v z).card then 3 * (observed F v z t u).card
  else (observed F v z t u).card

theorem observed_point (G F : SimpleGraph V) (v : Fin 4 → V) (z t u : V) :
    observedCost F v z t u ≤ repeatWeight G F v z +
    3 * (noise G F v z t).card + 3 * (noise G F v z u).card := by
  have h := (card_le_card (observed_subset G F v z t u)).trans
    ((card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _))
  unfold observedCost repeatWeight
  split <;> split <;> omega

theorem first_error {T : V → ℕ} (row : ∀ t, (∑ u, w t u) ≤ H) (small : (∑ t, T t) ≤ 4) :
    (∑ t, ∑ u, w t u * (3 * T t)) ≤ 12*H := by
  have h := sum_le_sum (s := univ) fun t _ => Nat.mul_le_mul_right (3 * T t) (row t)
  simp_rw [← Finset.sum_mul]
  apply h.trans
  rw [← Finset.mul_sum,← Finset.mul_sum]
  have m := Nat.mul_le_mul_left (3*H) small
  linarith only [m]

theorem second_error {T : V → ℕ} (col : ∀ u, (∑ t, w t u) ≤ H) (small : (∑ u, T u) ≤ 4) :
    (∑ t, ∑ u, w t u * (3 * T u)) ≤ 12*H := by
  rw [sum_comm]
  exact first_error (w := fun u t => w t u) col small

theorem observed_weight (le : F ≤ G) (v : Fin 4 → V) (z : V)
    (row : ∀ t, (∑ u, w t u) ≤ H) (col : ∀ u, (∑ t, w t u) ≤ H) :
    (∑ t, ∑ u, w t u * observedCost F v z t u) ≤
      (∑ t, ∑ u, w t u) * repeatWeight G F v z + 24*H := by
  have h := sum_le_sum (s := univ) (fun t _ => sum_le_sum (s := univ)
    (fun u _ => Nat.mul_le_mul_left (w t u) (observed_point G F v z t u)))
  apply h.trans
  simp only [mul_add,sum_add_distrib]
  have a := first_error row (noise_total le v z)
  have b := second_error col (noise_total le v z)
  simp only [Finset.sum_mul]
  linarith only [a,b]

end Erdos917.Sample
