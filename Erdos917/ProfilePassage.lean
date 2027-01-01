import Erdos917.ProfileLowColumns

/-!
# Two failed targets along one fixed path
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
  {j₀ : ℕ} {S₁ S₂ D₀ : Finset V} {w₀ : V}

/-- The four-vertex tests use rows that see the fixed path y, p, z. -/
structure Passage (G : SimpleGraph V) (A B C O R P Q D : Finset V)
    (q β : ℝ) (r d k : ℕ) (p y z : V) : Prop where
  tests : Probe G A B C O R q β r d
  strong : Parts G A B C O q β (r+k)
  alt : TwoSides G A (B \ P) (C \ Q) r
  pair : SparsePair G B C (A.card*q) P Q
  kept : p ∈ R
  first : y ∈ hits G (B \ P) p
  last : z ∈ hits G Q p
  small : (hits G (B \ P) z).card ≤ r
  start : D ⊆ hits G A y
  middle : D ⊆ hits G A p
  finish : D ⊆ hits G A z
  large : (P.card:ℝ)+r < D.card

theorem Passage.rows (h : Passage G A B C O R P Q D q β r d k p y z) : D ⊆ A :=
  h.start.trans hits_sub

theorem Passage.many (h : Passage G A B C O R P Q D q β r d k p y z) : r < D.card := by
  have l : (r:ℝ) < D.card := by linarith only [h.large,Nat.cast_nonneg (α := ℝ) P.card]
  exact_mod_cast l

theorem Passage.column (h : Passage G A B C O R P Q D q β r d k p y z) : z ∈ C :=
  h.pair.right (hits_sub h.last)

theorem Passage.tested (h : Passage G A B C O R P Q D q β r d k p y z) (bb : b ∈ B) :
    ({p,y,z,b} : Finset V) ⊆ R := by
  have a := h.tests.in_B (sdiff_subset (hits_sub h.first))
  simp [insert_subset_iff,h.kept,a,h.tests.swap.in_B h.column,h.tests.in_B bb]

theorem Passage.refuse_left (h : Passage G A B C O R P Q D q β r d k p y z)
    (xm : x ∈ D) (um : u ∈ hits G P z \ lowColumns G P (C \ Q) r) :
    ¬Pass G r {p,y,z,b} x u := by
  rintro ⟨f,c,t⟩
  obtain ⟨up,high⟩ := mem_sdiff.mp um
  have xa := h.rows xm
  have ub := h.pair.left (hits_sub up)
  have v := h.tests.parts.in_view h.tests.crit xa ub c
  have ez := v.center_color h.tests.parts ub h.column (hits_iff.mp up).2.symm (t z (by simp))
  have ep := v.fixed_one ez (hits_iff.mp h.last).2.symm (hits_iff.mp (h.middle xm)).2.symm
    (t p (by simp))
  have ey := v.contact_color ep (hits_iff.mp h.first).2 (hits_iff.mp (h.start xm)).2.symm
    (t y (by simp))
  have ex := (h.alt.order xa c).resolve_left (fun e => e.1 y (hits_sub h.first) ey)
  obtain ⟨w,m,e⟩ := v.sees_third sdiff_subset (low_large (hits_sub up) high)
  exact ex.2 w m e

theorem Passage.refuse_right (h : Passage G A B C O R P Q D q β r d k p y z)
    (bm : b ∈ hits G P z)
    (xm : x ∈ D) (uc : u ∈ C) (ub : G.Adj u b)
    (high : (r:ℝ) < (hits G (B \ P) u).card) : ¬Pass G r {p,y,z,b} x u := by
  rintro ⟨f,c,t⟩
  have xa := h.rows xm
  have v := h.tests.parts.flip.in_view h.tests.crit xa uc c
  obtain ⟨w,m,e⟩ := v.sees_third sdiff_subset high
  have ex := (h.alt.order xa c).resolve_left (fun v => v.1 w m e)
  have ey := ((t y (by simp)).1 (hits_iff.mp (h.start xm)).2.symm).resolve_left
    (ex.1 y (hits_sub h.first))
  have ep := v.fixed_one ey (hits_iff.mp h.first).2.symm (hits_iff.mp (h.middle xm)).2.symm
    (t p (by simp))
  have ez := v.contact_color ep (hits_iff.mp h.last).2 (hits_iff.mp (h.finish xm)).2.symm
    (t z (by simp))
  have eb := v.center_color h.tests.parts.flip uc (h.pair.left (hits_sub bm)) ub.symm
    (t b (by simp))
  exact v.no_other (by rw [v.conflict]; decide) (hits_iff.mp bm).2 ez eb

end Erdos917.Profile
