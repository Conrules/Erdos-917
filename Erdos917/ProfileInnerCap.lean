import Erdos917.ProfileInnerCost

/-!
# Two contacts in the retained parts bound an entire second neighborhood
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

theorem Probe.kept_contact (s : Probe G A B C O R q β r d)
    (h : CommonSets G A B C q β r P Q) (e : Anchors G A (B \ P) (C \ Q) r)
    (pr : p ∈ R) (ym : y ∈ hits G (B \ P) p) (zm : z ∈ hits G (C \ Q) p) :
    ((hits G A p).card:ℝ)+(hits G A y).card ≤ (A.card:ℝ)+r :=
  e.single_cap s sdiff_subset pr ym (hits_mono sdiff_subset zm) (h.outsideC z (hits_sub zm))

theorem Probe.kept_small (s : Probe G A B C O R q β r d)
    (h : CommonSets G A B C q β r P Q) (e : Anchors G A (B \ P) (C \ Q) r)
    (pr : p ∈ R) (ym : y ∈ hits G (B \ P) p) (zm : z ∈ hits G (C \ Q) p) :
    ((hits G A p).card:ℝ) < A.card*β := by
  linarith only [s.kept_contact h e pr ym zm,s.parts.BA_degree (sdiff_subset (hits_sub ym))]

theorem Probe.kept_total (s : Probe G A B C O R q β r d)
    (h : CommonSets G A B C q β r P Q) (e : Anchors G A (B \ P) (C \ Q) r)
    (pr : p ∈ R) (am : a ∈ hits G A p)
    (ym : y ∈ hits G (B \ P) p) (zm : z ∈ hits G (C \ Q) p)
    (big : 2*(A.card:ℝ)*q < ((hits G B p).card:ℝ)+(hits G C p).card) :
    ((hits G A p).card:ℝ)+(hits G C p).card < A.card*β := by
  have yb := hits_mono (G := G) (v := p) (show B \ P ⊆ B from sdiff_subset) ym
  have small : ((hits G C y).card:ℝ)+(hits G C p).card ≤ C.card :=
    le_of_not_gt fun high => not_le.mpr big (s.triangle_degree pr am yb high)
  linarith only [s.kept_contact h e pr ym zm,s.parts.deg_B (hits_sub yb),s.parts.other,small]

theorem Probe.inner_allowance (s : Probe G A B C O R q β r d)
    (pr : p ∈ R) (am : a ∈ hits G A p) (h : SparsePair G B C τ P Q)
    (pl : P.card ≤ l) (ql : Q.card ≤ l) (positive : 0 < l)
    (few : vacancies G B C + l^2 ≤
      P.card*((C.card:ℝ)-Q.card-τ)+Q.card*((B.card:ℝ)-P.card-τ)+
      vacancies G (B \ P) (C \ Q)+l*M)
    (floor : 2*(A.card:ℝ)*q ≤ M) :
    ((hits G P p).card:ℝ)+(hits G Q p).card ≤ M := by
  rcases lt_or_ge (2*(A.card:ℝ)*q) (((hits G B p).card:ℝ)+(hits G C p).card) with big|low
  · apply le_of_mul_le_mul_left _ positive
    linarith only [few,s.inner_sum pr am big h pl ql]
  have a : ((hits G P p).card:ℝ) ≤ (hits G B p).card :=
    Nat.cast_le.mpr (card_le_card (hits_mono h.left))
  have b : ((hits G Q p).card:ℝ) ≤ (hits G C p).card :=
    Nat.cast_le.mpr (card_le_card (hits_mono h.right))
  linarith only [a,b,low,floor]

end Erdos917.Profile
