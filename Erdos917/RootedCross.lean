import Erdos917.RootedHits

/-!
# Two sets of neighbors with different trace bounds
-/

namespace Erdos917.Rooted
open Finset SimpleGraph EdgeRows
open scoped Classical

variable {V : Type*} {G : SimpleGraph V} {H A U : Finset V} {v a y : V} {m k : ℕ}

noncomputable def deg (G : SimpleGraph V) (H : Finset V) (y : V) : ℝ :=
  (within G H y).card

theorem deg_nonneg (G : SimpleGraph V) (H : Finset V) (y : V) :
    0 ≤ deg G H y := Nat.cast_nonneg _

theorem deg_le (G : SimpleGraph V) (H : Finset V) (y : V) :
    deg G H y ≤ H.card := Nat.cast_le.mpr (card_le_card (filter_subset _ _))

theorem deg_sum (G : SimpleGraph V) (U A : Finset V) (f : V → ℝ) :
    (∑ y ∈ U, deg G A y*f y) = ∑ a ∈ A, ∑ y ∈ within G U a, f y := by
  change (∑ y ∈ U, ((within G A y).card : ℝ)*f y) = _
  simp_rw [← nsmul_eq_mul,← sum_const]
  simp only [within,sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => sum_congr rfl fun y _ => ?_
  rw [G.adj_comm y a]

variable [Fintype V]

theorem single_charge (crit : EdgeCritical G 5) (sub : H ⊆ outNbr G v)
    (vy : G.Adj v y) (ha : a ∈ within G H y) (h : TraceBound G (within G H y) m) :
    deg G H y ^ 2 - (m+2 : ℝ)*deg G H y ≤ m*hits G H v a y := by
  have price := local_square crit sub vy ha h
  have smaller : (within G H y).erase a ⊆ H := (erase_subset a (within G H y)).trans (filter_subset _ _)
  have vol := volume_bound G v a y smaller
  have sz : (((within G H y).erase a).card : ℝ) ≤ (within G H y).card :=
    Nat.cast_le.mpr (card_le_card (erase_subset _ _))
  have cap := vol.trans (add_le_add sz le_rfl)
  unfold deg
  linarith only [price,mul_le_mul_of_nonneg_left cap (Nat.cast_nonneg (α := ℝ) m)]

theorem cross_bound (crit : EdgeCritical G 5) (sub : H ⊆ outNbr G v)
    (inside : U ⊆ H) (other : A ⊆ H)
    (left : ∀ y ∈ U, TraceBound G (within G H y) m)
    (right : ∀ a ∈ A, TraceBound G (within G U a) k) :
    (∑ y ∈ U, deg G A y*(deg G H y ^ 2-(m+2 : ℝ)*deg G H y)) ≤
      (A.card : ℝ)*(m*(H.card : ℝ)^2*k) := by
  rw [deg_sum]
  have one (a : V) (ha : a ∈ A) :
      (∑ y ∈ within G U a, (deg G H y ^ 2-(m+2 : ℝ)*deg G H y)) ≤
        m*(H.card : ℝ)^2*k := by
    have bound := (right a ha).mono (show within G (within G U a) a ⊆ within G U a
      from filter_subset _ _)
    have cap := hits_bound bound H v
    calc
      _ ≤ ∑ y ∈ within G U a, (m:ℝ)*hits G H v a y := by
        refine sum_le_sum fun y hy => ?_
        obtain ⟨hu,hit⟩ := mem_within.mp hy
        exact single_charge crit sub ((mem_outNbr G).mp (sub (inside hu)))
          (mem_within.mpr ⟨other ha,hit.symm⟩) (left y hu)
      _ ≤ _ := by
        rw [← mul_sum,mul_assoc]
        exact mul_le_mul_of_nonneg_left cap (Nat.cast_nonneg _)
  simpa only [sum_const,nsmul_eq_mul] using sum_le_sum one

end Erdos917.Rooted
