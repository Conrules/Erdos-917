import Erdos917.ProfileInnerCap
import Erdos917.ProfileEligible

/-!
# Simultaneous payment with a reduced cutoff in the largest part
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
  {D H X₁ Y₁ : Finset V} {i j : Fin 5} {M m l t g : ℝ}
  {T : Finset (V × V)} {K : Finset V} {ω : V × V → ℝ} {ϕ : V → ℝ}
  {Z : V → Finset V} {L₀ : V → Prop}
  {J D₁ D₂ : Finset V} {d₀ : V → ℕ}
  {c₁ c₂ c₃ : V → V} {e : V × V} {ρ ξ ℓ γ : ℝ}

theorem hits_partition (G : SimpleGraph V) (p : V) (sub : P ⊆ B) :
    ((hits G (B \ P) p).card:ℝ)+(hits G P p).card = (hits G B p).card := by
  have h : hits G (B \ P) p = hits G B p \ hits G P p := by
    ext v
    simp only [hits_iff,mem_sdiff]
    tauto
  rw [h,← Nat.cast_add,card_sdiff_add_card_eq_card (hits_mono sub)]

theorem Probe.kept_payment (s : Probe G A B C O R q β r d)
    (h : CommonSets G A B C q β r P Q) (e : Anchors G A (B \ P) (C \ Q) r)
    (pr : p ∈ R) (am : a ∈ hits G A p)
    (ym : y ∈ hits G (B \ P) p) (zm : z ∈ hits G (C \ Q) p)
    (low : A.card*β+3*(A.card*q) ≤ (A.card:ℝ))
    (size : A.card*β+A.card*q+P.card ≤ (A.card:ℝ))
    (room : τ+A.card*q+(hits G P p).card+(hits G Q p).card ≤ (A.card:ℝ)) :
    max 0 (τ-(hits G A p).card) + max 0 (A.card*q-(hits G (B \ P) p).card) +
      max 0 (A.card*q-(hits G (C \ Q) p).card) ≤ expense G A B C q p := by
  have b := e.contact_cap s sdiff_subset sdiff_subset pr am zm
  have c := e.swap.contact_cap s.swap sdiff_subset sdiff_subset pr am ym
  rw [max_eq_right (sub_nonneg.mpr b),max_eq_right (sub_nonneg.mpr c)]
  have i := hits_partition G p h.sparse.left
  have j := hits_partition G p h.sparse.right
  have bound := expense_bound G A B C q p
  rcases le_total ((hits G A p).card:ℝ) τ with cheap|dear
  · rw [max_eq_right (sub_nonneg.mpr cheap)]
    linarith only [i,j,room,bound]
  rw [max_eq_left (sub_nonpos.mpr dear)]
  rcases le_or_gt (((hits G B p).card:ℝ)+(hits G C p).card)
    (2*(A.card:ℝ)*q) with few|many
  · linarith only [s.kept_small h e pr ym zm,few,low,bound,
      Nat.cast_nonneg (α := ℝ) (hits G (B \ P) p).card,
      Nat.cast_nonneg (α := ℝ) (hits G (C \ Q) p).card]
  linarith only [s.kept_total h e pr am ym zm many,size,hits_le G P p,i,bound,
    Nat.cast_nonneg (α := ℝ) (hits G (C \ Q) p).card]

end Erdos917.Profile
