import Erdos917.ProfileEligible
import Erdos917.ProfileTails

/-!
# Certifying selected contact sets from the missing degree tails
-/

namespace Erdos917.Profile
open Finset
open scoped Classical

open SimpleGraph Region

variable {V : Type*} {G : SimpleGraph V}
  {A B C O U W R L P Q X Y X₀ Y₀ : Finset V} {u v x y z p a b : V}
  {r k h s n d α μ : ℕ} {q θ β δ E τ η : ℝ}
  {w : V} {F : V → V → V → Fin 5} {f : V → Fin 5}
  {Ω : ℝ} {κ ν : ℕ}

theorem scope_hits (m : y ∈ scope G B C h) :
    C.card ≤ (hits G C y).card+h := by
  have e := (mem_filter.mp m).2
  rw [near_hits] at e
  omega

theorem path_meet (ym : y ∈ scope G B C h) (um : u ∈ scope G B C k)
    (room : h+k+s ≤ C.card) :
    (s:ℝ) ≤ (hits G (hits G C y) u).card := by
  have eq : hits G (hits G C y) u = hits G C y ∩ hits G C u := by
    ext x
    simp only [hits_iff,mem_inter]
    tauto
  rw [eq]
  have a := scope_hits ym
  have b := scope_hits um
  have c := intersect_count (A := hits G C y) (B := hits G C u) (S := C) hits_sub hits_sub
  exact Nat.cast_le.mpr (by omega)

theorem path_count (ym : y ∈ scope G B C h) (room : h+k+s ≤ C.card)
    (many : tailSize G B C k+d ≤ (hits G B z).card) :
    (d:ℝ)*s ≤ between G (hits G B z) (hits G C y) := by
  let D := hits G B z ∩ scope G B C k
  have low : d ≤ D.card := by
    have a := scope_add_tail G B C k
    have b := card_le_card (show hits G B z ∪ scope G B C k ⊆ B from
      union_subset hits_sub scope_sub)
    have c := card_union_add_card_inter (hits G B z) (scope G B C k)
    unfold D
    omega
  have sub := between_mono (G := G) (show D ⊆ hits G B z from inter_subset_left)
    (Subset.refl (hits G C y))
  refine le_trans ?_ sub
  have t := sum_le_sum (s := D) (fun u hu => path_meet ym (mem_inter.mp hu).2 room)
  rw [sum_const,nsmul_eq_mul] at t
  exact le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr low) (Nat.cast_nonneg _)) t

theorem Parts.scope_eligible (a : Parts G A B C O q β n)
    (room : h+k+s ≤ C.card)
    (tail : (tailSize G B C k:ℝ)+d ≤ A.card*q+n)
    (loss : ((B.card:ℝ)+C.card)*r < (d:ℝ)*s) :
    Eligible G B C r (scope G B C h) := by
  refine ⟨scope_sub,?_⟩
  intro y ym z zc
  have e : (tailSize G B C k:ℝ)+d ≤ (hits G B z).card :=
    tail.trans (a.flip.BC_degree zc).le
  exact loss.trans_le (path_count ym room (by exact_mod_cast e : tailSize G B C k+d ≤ (hits G B z).card))

end Erdos917.Profile
