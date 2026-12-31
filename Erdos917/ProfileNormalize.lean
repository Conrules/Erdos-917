import Erdos917.ProfilePartition

/-!
# Deriving the two shape parameters from the actual part sizes
-/

namespace Erdos917.Profile
open Finset
open scoped Classical

open SimpleGraph ColumnElim

variable {V : Type*} {G : SimpleGraph V} {A B C O : Finset V} {x y : V}
  {f : V → Fin 5} {r μ g : ℕ}
  {seen large : B → Prop} {b : B} {a : A}
  {E : B → Prop} {R : Finset V} {M : B → Finset A}
  {F : B → A → V → Fin 5}
  {a₀ q θ β w : ℝ}
  {P Q : Finset (Fin 5)} {k : ℕ} {i j d l : Fin 5}
  {S : Finset V} {η δ γ : ℝ} {n : ℕ}

theorem Division.shape (d : Division G S A B C) (h : HighInside G S η)
    (pos : 0 < (A.card:ℝ)) (marg : 0 < η) :
    ∃ q θ : ℝ, η ≤ q ∧ q ≤ θ ∧ θ ≤ 1/2 ∧
      (B.card:ℝ) = A.card*(1+q-θ) ∧ (C.card:ℝ) = A.card*(q+θ) ∧
      (S.card:ℝ) = 2*A.card*(1+q) := by
  let q := ((S.card:ℝ)-2*A.card)/(2*A.card)
  let θ := (C.card:ℝ)/A.card-q
  have e : (A.card:ℝ)*q = ((S.card:ℝ)-2*A.card)/2 := by
    unfold q
    field_simp
  have f : (A.card:ℝ)*θ = (C.card:ℝ) - A.card*q := by
    unfold θ
    rw [mul_sub,mul_div_cancel₀ _ pos.ne']
  have t : (A.card:ℝ)+B.card+C.card = S.card := by exact_mod_cast d.total
  have ab : (B.card:ℝ) ≤ A.card := by exact_mod_cast d.ab
  have bc : (C.card:ℝ) ≤ B.card := by exact_mod_cast d.bc
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < A.card by exact_mod_cast pos)
  let a : A := ⟨u,hu⟩
  have deg := h.two a d.left d.cover
  refine ⟨q,θ,?_,?_,?_,?_,?_,?_⟩
  · apply le_of_mul_le_mul_left _ pos
    linarith only [deg,near_upper G B a.val,near_upper G C a.val,e,t,
      mul_le_mul_of_nonneg_left d.largest.2 marg.le]
  · apply le_of_mul_le_mul_left _ pos
    linarith only [e,f,t,ab]
  · apply le_of_mul_le_mul_left _ pos
    linarith only [e,f,t,bc]
  · linarith only [e,f,t]
  · linarith only [f]
  · linarith only [e]

theorem Division.parts [Fintype V] (d : Division G S A B C) (h : HighInside G S η)
    (pos : 0 < (A.card:ℝ)) (marg : 0 < η) (hr : (r:ℝ) < η*A.card) :
    ∃ q θ : ℝ, η ≤ q ∧ θ ≤ 1/2 ∧ Parts G A B C (univ \ S) q θ r := by
  obtain ⟨q,θ,low,le,half,side,other,tot⟩ := d.shape h pos marg
  have key : (A.card:ℝ)*(1+q)+r < (1/2+η)*S.card := by
    linarith only [tot,hr,mul_le_mul_of_nonneg_left d.largest.2 marg.le]
  refine ⟨q,θ,low,half,pos,marg.trans_le low,le,by linarith only [le,half],
    side,other,d.separate,d.left,d.middle,d.right,?_,?_,?_,?_⟩
  · intro v
    by_cases e : v ∈ S
    · have m := (d.cover v).mp e
      tauto
    exact .inr (.inr (.inr (mem_sdiff.mpr ⟨mem_univ _,e⟩)))
  · exact fun a => key.trans_le (h.two a d.left d.cover)
  · exact fun b => key.trans_le (h.two b d.middle d.second_cover)
  · exact fun c => key.trans_le (h.two c d.right d.third_cover)

theorem Division.partition [Fintype V] (d : Division G S A B C) :
    A.card+B.card+C.card+(univ \ S).card = Fintype.card V := by
  rw [d.total,card_sdiff_of_subset (subset_univ _),card_univ,
    Nat.add_sub_of_le (card_le_univ S)]

end Erdos917.Profile
