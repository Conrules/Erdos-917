import Erdos917.ProfileJointVacancy
import Erdos917.ProfileSharpContact
import Erdos917.ProfileNoTriangle

/-!
# An outside contact forces a missing rectangle inside the exceptional sets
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

theorem SparsePair.inner_cost (h : SparsePair G B C τ P Q) :
    P.card*((C.card:ℝ)-Q.card-τ)+Q.card*((B.card:ℝ)-P.card-τ) +
      vacancies G (B \ P) (C \ Q) + vacancies G P Q ≤ vacancies G B C := by
  have a := h.toC.cost
  have b := h.toB.cost
  rw [card_remove h.right] at a
  rw [card_remove h.left,vacancies_swap] at b
  have part (U : Finset V) : vacancies G U Q + vacancies G U (C \ Q) =
      vacancies G U C := by
    rw [vacancies_swap G _ Q,vacancies_swap G _ (C \ Q),vacancies_swap G _ C]
    exact vacancies_split h.right
  linarith only [a,b,part P,part (B \ P),vacancies_split (G := G) (C := C) h.left]

theorem Probe.contacts_inner (g : Probe G A B C O R q β r d)
    (pr : p ∈ R) (am : a ∈ hits G A p)
    (big : 2*(A.card:ℝ)*q < ((hits G B p).card:ℝ)+(hits G C p).card)
    (pb : P ⊆ B) (qc : Q ⊆ C) :
    ((hits G P p).card:ℝ)*(hits G Q p).card ≤ vacancies G P Q := by
  have no : between G (hits G P p) (hits G Q p) = 0 :=
    between_empty (fun _ u _ v => g.no_pair pr am big (hits_mono pb u) (hits_mono qc v))
  have t := between_vacancies G (hits G P p) (hits G Q p)
  rw [no,zero_add] at t
  rw [← t]
  exact (vacancies_mono hits_sub).trans (vacancies_side hits_sub)

theorem Probe.inner_cost (g : Probe G A B C O R q β r d)
    (pr : p ∈ R) (am : a ∈ hits G A p)
    (big : 2*(A.card:ℝ)*q < ((hits G B p).card:ℝ)+(hits G C p).card)
    (h : SparsePair G B C τ P Q) :
    P.card*((C.card:ℝ)-Q.card-τ)+Q.card*((B.card:ℝ)-P.card-τ) +
      vacancies G (B \ P) (C \ Q) + ((hits G P p).card:ℝ)*(hits G Q p).card ≤
        vacancies G B C :=
  (add_le_add le_rfl (g.contacts_inner pr am big h.left h.right)).trans h.inner_cost

theorem contacts_sum {u v l : ℝ} (a : u ≤ l) (b : v ≤ l) :
    l*(u+v) ≤ l^2+u*v := by
  linarith only [mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr b)]

theorem Probe.inner_sum (g : Probe G A B C O R q β r d)
    (pr : p ∈ R) (am : a ∈ hits G A p)
    (big : 2*(A.card:ℝ)*q < ((hits G B p).card:ℝ)+(hits G C p).card)
    (h : SparsePair G B C τ P Q) (pl : P.card ≤ l) (ql : Q.card ≤ l) :
    P.card*((C.card:ℝ)-Q.card-τ)+Q.card*((B.card:ℝ)-P.card-τ) +
      vacancies G (B \ P) (C \ Q) + l*((hits G P p).card+((hits G Q p).card:ℝ)) ≤
        vacancies G B C + l^2 := by
  have v := contacts_sum ((hits_le G P p).trans pl) ((hits_le G Q p).trans ql)
  linarith only [v,g.inner_cost pr am big h]

end Erdos917.Profile
