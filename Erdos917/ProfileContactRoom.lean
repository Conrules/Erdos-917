import Erdos917.ProfileThinNeighbor

/-!
# The mixed payment only needs a bound on the larger exceptional set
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

theorem TwoSides.all_exceptional (alt : TwoSides G A (B \ P) (C \ Q) r)
    (s : Probe G A B C O R q β r d) (pr : p ∈ R)
    (am : a ∈ hits G A p) (zm : z ∈ hits G (C \ Q) p)
    (big : 2*(A.card:ℝ)*q < ((hits G B p).card:ℝ)+(hits G C p).card) :
    hits G B p ⊆ P := by
  intro u m
  by_contra notP
  have keep : u ∈ hits G (B \ P) p :=
    hits_iff.mpr ⟨mem_sdiff.mpr ⟨hits_sub m,notP⟩,(hits_iff.mp m).2⟩
  exact not_le.mpr big (alt.contact_total sdiff_subset sdiff_subset s pr am keep zm)

theorem TwoSides.single_bound (alt : TwoSides G A (B \ P) (C \ Q) r)
    (qc : Q ⊆ C) (s : Probe G A B C O R q β r d) (pr : p ∈ R)
    (am : a ∈ hits G A p) (zm : z ∈ hits G (C \ Q) p)
    (low : 2*(A.card:ℝ)*q ≤ M)
    (size : A.card*q+Q.card ≤ M) (both : (P.card:ℝ)+Q.card ≤ M+A.card*q) :
    ((hits G B p).card:ℝ)+(hits G Q p).card ≤ M := by
  rcases le_or_gt (((hits G B p).card:ℝ)+(hits G C p).card) (2*(A.card:ℝ)*q) with few|big
  · have h : ((hits G Q p).card:ℝ) ≤ (hits G C p).card :=
      Nat.cast_le.mpr (card_le_card (hits_mono qc))
    linarith only [few,h,low]
  rcases le_or_gt ((hits G B p).card:ℝ) (A.card*q) with le|gt
  · linarith only [le,size,hits_le G Q p]
  have v : ((hits G B p).card:ℝ) ≤ P.card :=
    Nat.cast_le.mpr (card_le_card (alt.all_exceptional s pr am zm big))
  linarith only [both,v,alt.thin_cost qc s pr am zm gt big]

/-- Full first charge and a single charge on the retained part of C. -/
theorem TwoSides.pay_one (alt : TwoSides G A (B \ P) (C \ Q) r)
    (qc : Q ⊆ C) (s : Probe G A B C O R q β r d) (pr : p ∈ R)
    (am : a ∈ hits G A p) (zm : z ∈ hits G (C \ Q) p)
    (low : τ+2*(A.card:ℝ)*q ≤ A.card)
    (size : τ+A.card*q+Q.card ≤ A.card)
    (both : τ+(P.card:ℝ)+Q.card ≤ A.card+A.card*q)
    (cheap : ((hits G A p).card:ℝ) ≤ τ) :
    max 0 (τ-(hits G A p).card)+(A.card*q-(hits G (C \ Q) p).card) ≤ expense G A B C q p := by
  have v := alt.single_bound qc s pr am zm
    (M := (A.card:ℝ)-τ) (by linarith only [low]) (by linarith only [size])
      (by linarith only [both])
  rw [max_eq_right (sub_nonneg.mpr cheap)]
  linarith only [v,hits_partition G p qc,expense_bound G A B C q p]

end Erdos917.Profile
