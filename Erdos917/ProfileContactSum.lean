import Erdos917.ProfileContactRoom

/-!
# Simultaneous full charges at two accepted contacts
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

theorem TwoSides.pay_two (alt : TwoSides G A (B \ P) (C \ Q) r)
    (s : Probe G A B C O R q β r d) (pr : p ∈ R)
    (am : a ∈ hits G A p) (ym : y ∈ hits G (B \ P) p) (zm : z ∈ hits G (C \ Q) p)
    (low : τ+3*(A.card:ℝ)*q ≤ A.card)
    (cheap : ((hits G A p).card:ℝ) ≤ τ) :
    max 0 (τ-(hits G A p).card)+max 0 (A.card*q-(hits G (B \ P) p).card)+
    max 0 (A.card*q-(hits G (C \ Q) p).card) ≤ expense G A B C q p := by
  have h := alt.contact_total sdiff_subset sdiff_subset s pr am ym zm
  have m := mul_pos s.parts.pos s.parts.q0
  have b : max 0 (A.card*q-(hits G (B \ P) p).card) ≤ A.card*q :=
    max_le m.le (sub_le_self _ (Nat.cast_nonneg _))
  have c : max 0 (A.card*q-(hits G (C \ Q) p).card) ≤ A.card*q :=
    max_le m.le (sub_le_self _ (Nat.cast_nonneg _))
  rw [max_eq_right (sub_nonneg.mpr cheap)]
  linarith only [h,b,c,low,expense_bound G A B C q p]

theorem TwoSides.pay_accepted (alt : TwoSides G A (B \ P) (C \ Q) r)
    (s : Probe G A B C O R q β r d)
    (e : Anchors G A (B \ P) (C \ Q) r)
    (cross : ∀ z ∈ C \ Q, A.card*q < ((hits G (B \ P) z).card:ℝ))
    (pr : p ∈ R) (am : a ∈ hits G A p)
    (ym : y ∈ hits G (B \ P) p) (zm : z ∈ hits G (C \ Q) p)
    (low : A.card*β+3*(A.card:ℝ)*q ≤ A.card) :
    max 0 (A.card*β-(hits G A p).card)+max 0 (A.card*q-(hits G (B \ P) p).card)+
    max 0 (A.card*q-(hits G (C \ Q) p).card) ≤ expense G A B C q p := by
  have h := e.single_cap s sdiff_subset pr ym (hits_mono sdiff_subset zm) (cross _ (hits_sub zm))
  apply alt.pay_two s pr am ym zm low
  linarith only [h,s.parts.BA_degree (sdiff_subset (hits_sub ym))]

theorem TwoSides.pay_first (alt : TwoSides G A (B \ P) (C \ Q) r)
    (pb : P ⊆ B) (s : Probe G A B C O R q β r d) (pr : p ∈ R)
    (am : a ∈ hits G A p) (ym : y ∈ hits G (B \ P) p)
    (low : τ+2*(A.card:ℝ)*q ≤ A.card)
    (size : τ+A.card*q+P.card ≤ A.card)
    (both : τ+(P.card:ℝ)+Q.card ≤ A.card+A.card*q)
    (cheap : ((hits G A p).card:ℝ) ≤ τ) :
    max 0 (τ-(hits G A p).card)+(A.card*q-(hits G (B \ P) p).card) ≤ expense G A B C q p := by
  have h := alt.swap.pay_one pb s.swap pr am ym low size (by linarith only [both]) cheap
  unfold expense at h ⊢
  rw [sub_right_comm _ ((hits G C p).card:ℝ) ((hits G B p).card:ℝ)] at h
  exact h

end Erdos917.Profile
