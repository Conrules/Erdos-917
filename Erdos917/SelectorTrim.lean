import Erdos917.DrawAggregate

/-!
# Trimming cells with many conflicts in a single column
-/

namespace Erdos917.Selector
open Finset SimpleGraph
open scoped Classical

noncomputable section

open Draw

variable {V : Type*} [Fintype V] {A N : V → Finset V} {R : V → V → Finset V}
  {k L : ℝ} {x y z : V}

def bad (R : V → V → Finset V) (y x : V) : Finset V :=
  univ.filter fun z => y ∈ R x z

def trim (N : V → Finset V) (R : V → V → Finset V) (L k : ℝ) (x : V) : Finset V :=
  (N x).filter fun y => ((bad R y x).card:ℝ) ≤ L*k

theorem trim_sub (h : y ∈ trim N R L k x) : y ∈ N x := (mem_filter.mp h).1

theorem row_loss (N : V → Finset V) (L : ℝ) (hk : 1 ≤ k)
    (size : ∀ x z, ((R x z).card:ℝ) ≤ k) (x : V) :
    L*(((N x).card:ℝ)-(trim N R L k x).card) ≤ (Fintype.card V:ℝ) := by
  let T := N x \ trim N R L k x
  have sub : trim N R L k x ⊆ N x := filter_subset _ _
  have eq : (T.card:ℝ) = ((N x).card:ℝ)-(trim N R L k x).card := by
    unfold T
    rw [card_sdiff_of_subset sub,Nat.cast_sub (card_le_card sub)]
  have step : ∑ y, ((bad R y x).card:ℝ) = ∑ z, ((R x z).card:ℝ) := by
    unfold bad
    simp_rw [← sum_boole]
    rw [sum_comm]
    simp
  have h : ∑ y ∈ T, L*k ≤ ∑ y, ((bad R y x).card:ℝ) := by
    refine le_trans (sum_le_sum (g:=fun y => ((bad R y x).card:ℝ)) fun y hy => ?_)
      (sum_le_sum_of_subset_of_nonneg (subset_univ T) fun y _ _ => Nat.cast_nonneg _)
    obtain ⟨mem,out⟩ := mem_sdiff.mp hy
    exact le_of_not_ge fun a => out (mem_filter.mpr ⟨mem,a⟩)
  rw [step] at h
  have total := h.trans (sum_le_sum (s:=univ) fun z _ => size x z)
  rw [sum_const,nsmul_eq_mul,eq,sum_const,nsmul_eq_mul,card_univ] at total
  apply le_of_mul_le_mul_right _ (by linarith only [hk] : 0 < k)
  linarith only [total]

theorem retained (hL : 1 ≤ L) (hk : 1 ≤ k)
    (size : ∀ x z, ((R x z).card:ℝ) ≤ k)
    (dense : 2*(Fintype.card V:ℝ)^2 ≤ L*length N) :
    1/L*(Fintype.card V:ℝ)^2 ≤ length (trim N R L k) := by
  have loss := sum_le_sum (s:=univ) fun x _ => row_loss N L hk size x
  rw [← mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul,card_univ] at loss
  rw [div_mul_eq_mul_div,div_le_iff₀ (by linarith : 0 < L)]
  unfold length at dense ⊢
  linarith only [loss,dense]

/-- A column relates a row to itself and to all its remaining conflicts. -/
def link (A : V → Finset V) (R : V → V → Finset V) (y x : V) : Finset V :=
  univ.filter fun z => y ∈ A x ∧ y ∈ A z ∧ (x = z ∨ y ∈ R x z)

theorem mem_link : z ∈ link A R y x ↔ y ∈ A x ∧ y ∈ A z ∧ (x = z ∨ y ∈ R x z) := by
  simp only [link,mem_filter,mem_univ,true_and]

theorem link_sym (sym : ∀ x z, R x z = R z x) (h : z ∈ link A R y x) :
    x ∈ link A R y z := by
  obtain ⟨u,v,w⟩ := mem_link.mp h
  rw [mem_link,sym z x,eq_comm (a:=z)]
  exact ⟨v,u,w⟩

theorem link_bound (N : V → Finset V) (R : V → V → Finset V)
    (hL : 1 ≤ L) (hk : 1 ≤ k) (y x : V) :
    ((link (trim N R L k) R y x).card:ℝ) ≤ 2*L*k := by
  have h := one_le_mul_of_one_le_of_one_le hL hk
  by_cases hy : y ∈ trim N R L k x
  · have sub : link (trim N R L k) R y x ⊆ insert x (bad R y x) := by
      intro z hz
      rw [mem_insert]
      exact (mem_link.mp hz).2.2.imp Eq.symm (fun e => mem_filter.mpr ⟨mem_univ _,e⟩)
    have aux := Nat.cast_le (α:=ℝ) |>.mpr ((card_le_card sub).trans (card_insert_le _ _))
    push_cast at aux
    linarith only [aux,h,(mem_filter.mp hy).2]
  have nil : link (trim N R L k) R y x = ∅ :=
    eq_empty_of_forall_notMem fun _ hz => hy (mem_link.mp hz).1
  rw [nil,card_empty,Nat.cast_zero]
  linarith only [h]

end

end Erdos917.Selector
