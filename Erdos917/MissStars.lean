import Erdos917.StopSeven

/-!
# Counting forbidden pairs of centers at a terminal vertex
-/

namespace Erdos917.Terminal
open SimpleGraph Finset
open scoped Classical

variable {A B : Fin 4 → Finset (Fin 4)} {i j k l : Fin 4}

/-- A j consists of centers where the label j has no recorded hit. -/
def weight (A : Fin 4 → Finset (Fin 4)) (j : Fin 4) := (A j).card - 1

def load (A : Fin 4 → Finset (Fin 4)) (k : Fin 4) : ℕ :=
  ∑ j, if k ∈ A j then weight A j else 0

def Covers (A : Fin 4 → Finset (Fin 4)) (k l : Fin 4) :=
  ∀ j, k ∈ A j → l ∉ A j

theorem load_le (small : ∑ j, weight A j ≤ 2) (k : Fin 4) : load A k ≤ 2 := by
  refine le_trans (sum_le_sum fun j _ => ?_) small
  split <;> omega

theorem weight_le (small : ∑ j, weight A j ≤ 2) (j : Fin 4) : weight A j ≤ 2 :=
  (single_le_sum (f:=weight A) (fun _ _ => Nat.zero_le _) (mem_univ j)).trans small

theorem proper (small : ∑ j, weight A j ≤ 2) (j : Fin 4) : ∃ k, k ∉ A j := by
  have e := weight_le small j
  by_contra! h
  have f : A j = univ := eq_univ_of_forall h
  simp [weight,f] at e

theorem sparse_or_empty (small : ∑ j, weight A j ≤ 2) :
    (∑ k, load A k ≤ 4) ∨ ∃ k, load A k = 0 := by
  by_cases one : ∀ j, weight A j ≤ 1
  · left
    unfold load
    rw [sum_comm]
    have t (j : Fin 4) : (∑ k, if k ∈ A j then weight A j else 0) ≤ 2*weight A j := by
      rw [← sum_filter,show univ.filter (fun k => k ∈ A j) = A j by ext; simp,
        sum_const,smul_eq_mul]
      apply Nat.mul_le_mul_right
      have u := one j
      unfold weight at u
      omega
    have s := sum_le_sum (s:=univ) (fun j _ => t j)
    rw [← mul_sum] at s
    omega
  push Not at one
  obtain ⟨j,big⟩ := one
  obtain ⟨k,out⟩ := proper small j
  right
  refine ⟨k,?_⟩
  have b : load A k + weight A j ≤ ∑ i, weight A i := by
    have r : weight A j = ∑ i, if i = j then weight A i else 0 := by simp
    unfold load
    rw [r,← sum_add_distrib]
    apply sum_le_sum
    intro i _
    by_cases eq : i = j
    · subst i
      simp [out]
    rw [if_neg eq,add_zero]
    split <;> omega
  omega

theorem low_center (a : ∑ j, weight A j ≤ 2) (b : ∑ j, weight B j ≤ 2) :
    ∃ k, load A k + load B k ≤ 2 := by
  rcases sparse_or_empty a with sa|⟨k,h⟩
  · rcases sparse_or_empty b with sb|⟨k,h⟩
    · by_contra! high
      have s := sum_le_sum (s:=univ) fun k _ => Nat.succ_le_of_lt (high k)
      rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at s
      omega
    exact ⟨k,by simpa [h] using load_le a k⟩
  exact ⟨k,by simpa [h] using load_le b k⟩

end Erdos917.Terminal
