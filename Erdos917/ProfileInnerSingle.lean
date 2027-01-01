import Erdos917.ProfileInnerPayment

/-!
# A third price is unnecessary when the opposite contact is absent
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

theorem Probe.kept_mixed (s : Probe G A B C O R q β r d)
    (h : SparsePair G B C (A.card*q) P Q) (e : Anchors G A (B \ P) (C \ Q) r)
    (pr : p ∈ R) (am : a ∈ hits G A p)
    (ym : y ∈ hits G (B \ P) p)
    (large : (hits G A p).card ≤ τ)
    (room : τ+A.card*q+(hits G P p).card+(hits G Q p).card ≤ (A.card:ℝ)) :
    max 0 (τ-(hits G A p).card) + (A.card*q-(hits G (B \ P) p).card) ≤
      expense G A B C q p := by
  have c := e.swap.contact_cap s.swap sdiff_subset sdiff_subset pr am ym
  rw [max_eq_right (sub_nonneg.mpr large)]
  linarith only [hits_partition G p h.left,hits_partition G p h.right,c,
    expense_bound G A B C q p,room]

theorem Probe.kept_at_rate (s : Probe G A B C O R q β r d)
    (h : CommonSets G A B C q β r P Q) (e : Anchors G A (B \ P) (C \ Q) r)
    (pr : p ∈ R) (am : a ∈ hits G A p)
    (ym : y ∈ hits G (B \ P) p) (zm : z ∈ hits G (C \ Q) p)
    (low : A.card*β+3*(A.card*q) ≤ (A.card:ℝ))
    (size : A.card*β+A.card*q+P.card ≤ (A.card:ℝ))
    (pl : P.card ≤ l) (ql : Q.card ≤ l) (positive : 0 < l)
    (few : vacancies G B C + l^2 ≤
      P.card*((C.card:ℝ)-Q.card-A.card*q)+Q.card*((B.card:ℝ)-P.card-A.card*q)+
      vacancies G (B \ P) (C \ Q)+l*M)
    (floor : 2*(A.card:ℝ)*q ≤ M) (room : τ+A.card*q+M ≤ (A.card:ℝ)) :
    max 0 (τ-(hits G A p).card) + max 0 (A.card*q-(hits G (B \ P) p).card) +
      max 0 (A.card*q-(hits G (C \ Q) p).card) ≤ expense G A B C q p := by
  apply s.kept_payment h e pr am ym zm low size
  linarith only [room,s.inner_allowance pr am h.sparse pl ql positive few floor]

end Erdos917.Profile
