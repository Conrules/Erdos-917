import Erdos917.ProfileGeodesic

/-!
# A bound on the number of vertices needed for a path test
-/

namespace Erdos917.Profile
open Finset
open scoped Classical

open SimpleGraph Region

variable {V : Type*} {G : SimpleGraph V}
  {A B C O U W R L T : Finset V} {u v x y z p b : V}
  {r k d i j ℓ : ℕ} {q β : ℝ} {w : ℕ → V} {f : V → Fin 5}

theorem Parts.total_T (s : Parts G A B C O q β r) :
    ((B ∪ C).card:ℝ) = A.card*(1+2*q) := by
  rw [card_union_of_disjoint s.shore_disjoint,Nat.cast_add]
  linarith only [s.side,s.other]

theorem Parts.deg_T (s : Parts G A B C O q β r) (ut : u ∈ B ∪ C) :
    A.card*(1+q)+r < ((hits G A u).card:ℝ)+(hits G (B ∪ C) u).card := by
  rw [parts_union s,Nat.cast_add]
  rcases mem_union.mp ut with ub|uc
  · linarith only [s.deg_B ub,Nat.cast_nonneg (α := ℝ) (hits G B u).card]
  · linarith only [s.flip.deg_B uc,Nat.cast_nonneg (α := ℝ) (hits G C u).card]

theorem path_sum (G : SimpleGraph V) (T : Finset V) (ℓ : ℕ) (w : ℕ → V) :
    (∑ i ∈ range (ℓ+1), (hits G T (w i)).card) =
      ∑ u ∈ T, ((range (ℓ+1)).filter fun i => G.Adj u (w i)).card := by
  simp only [hits,card_filter]
  exact sum_comm

theorem ShorePath.total_visits (a : ShorePath G B C y z ℓ w)
    (s : Parts G A B C O q β r) :
    (∑ i ∈ range (ℓ+1), ((hits G (B ∪ C) (w i)).card:ℝ)) ≤ 2*(B ∪ C).card := by
  have h : (∑ i ∈ range (ℓ+1), (hits G (B ∪ C) (w i)).card) ≤ 2*(B ∪ C).card := by
    rw [path_sum]
    apply le_trans (sum_le_sum fun _ h => a.visits s h)
    simp [mul_comm]
  exact_mod_cast h

theorem ShorePath.degree_sum (a : ShorePath G B C y z ℓ w)
    (s : Parts G A B C O q β r) :
    ((ℓ:ℝ)+1)*(A.card*(1+q)+r) <
      (∑ i ∈ range (ℓ+1), ((hits G A (w i)).card:ℝ)) + 2*(B ∪ C).card := by
  have h := sum_lt_sum_of_nonempty (show (range (ℓ+1)).Nonempty from ⟨0,mem_range.mpr (Nat.succ_pos ℓ)⟩)
    (fun i _ => s.deg_T (a.inside i))
  rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,sum_add_distrib] at h
  linarith only [h,a.total_visits s]

theorem ShorePath.test_size (a : ShorePath G B C y z ℓ w)
    (s : Parts G A B C O q β r)
    (budget : 2*((B ∪ C).card:ℝ) ≤ k*(A.card*q)) : ℓ+2 ≤ k := by
  by_contra! h
  have le : (k:ℝ) ≤ (ℓ:ℝ)+1 := by exact_mod_cast (show k ≤ ℓ+1 by omega)
  have lim := mul_le_mul_of_nonneg_right le (mul_pos s.pos s.q0).le
  have bound := sum_le_sum (s := range (ℓ+1)) fun i _ => hits_le G A (w i)
  rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] at bound
  have nr : 0 ≤ ((ℓ:ℝ)+1)*r := by positivity
  linarith only [a.degree_sum s,budget,lim,bound,nr]

end Erdos917.Profile
