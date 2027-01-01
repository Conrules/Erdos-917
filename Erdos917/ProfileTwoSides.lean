import Erdos917.ProfileThird
import Erdos917.ProfileInnerSingle

/-!
# Opposite color exclusions also control targets outside the retained columns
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

/-- Opposite exclusions even when the second endpoint is outside X and Y. -/
structure TwoSides (G : SimpleGraph V) (A X Y : Finset V) (r : ℕ) : Prop where
  order : ∀ {x y f}, x ∈ A → Dye G x y r f →
    ((∀ v ∈ X, f v ≠ 2) ∧ ∀ w ∈ Y, f w ≠ 1) ∨
    ((∀ v ∈ X, f v ≠ 1) ∧ ∀ w ∈ Y, f w ≠ 2)

theorem TwoSides.swap (h : TwoSides G A X Y r) : TwoSides G A Y X r := by
  constructor
  intro x y f xa c
  exact (h.order xa c).elim (fun t => .inr t.symm) (fun t => .inl t.symm)

theorem Parts.both_sides (s : Parts G A B C O q θ r)
    (window : ShiftWindow G A B C q θ r Ω)
    (pair : CommonPair G B C (A.card*q) Ω (A.card*(1-θ)) (A.card*θ) P Q) :
    TwoSides G A (B \ P) (C \ Q) r :=
  ⟨fun xa c => s.window_choice window pair xa c⟩

theorem TwoSides.contact_total (alt : TwoSides G A X Y r) (xb : X ⊆ B) (yc : Y ⊆ C)
    (g : Probe G A B C O R q β r d) (pr : p ∈ R)
    (am : a ∈ hits G A p)
    (yb : y ∈ hits G X p) (zc : z ∈ hits G Y p) :
    ((hits G B p).card:ℝ)+(hits G C p).card ≤ 2*(A.card:ℝ)*q := by
  by_contra! big
  obtain ⟨ym,yp⟩ := hits_iff.mp yb
  obtain ⟨zm,zp⟩ := hits_iff.mp zc
  obtain ⟨aa,ap⟩ := hits_iff.mp am
  have sub : ({p,a,y,z} : Finset V) ⊆ R := by
    simp [insert_subset_iff,pr,g.keepA aa,g.in_B (xb ym),g.swap.in_B (yc zm)]
  let T := B ∪ C
  have test := g.ready.sample (W := fun t => G.Adj t p ∧ G.Adj t a)
    sub (four_size _ _ _ _) g.small
    (inter_subset_left.trans hits_sub) (g.parts.common_A (xb ym) (yc zm))
  obtain ⟨x,xm,t,tm,_,⟨tp,ta⟩,f,col,fixed⟩ := test (fun x m => by
    refine ⟨(hits G T p ∩ hits G T a) ∩ hits G T x,inter_subset_right,
      g.common_T aa big (hits_sub (mem_inter.mp m).1),?_⟩
    intro u hu
    obtain ⟨up,ua⟩ := mem_inter.mp (mem_inter.mp hu).1
    exact ⟨(hits_iff.mp up).2,(hits_iff.mp ua).2⟩)
  obtain ⟨xy,xz⟩ := mem_inter.mp xm
  have xa : x ∈ A := hits_sub xy
  have impossible {D H : Finset V} (c : View G A D H r x t f) : False := by
    have hp := c.fixed_two aa ap.symm ta.symm tp.symm (fixed a (by simp)) (fixed p (by simp))
    have hy := c.fixed_one hp yp (hits_iff.mp xy).2.symm (fixed y (by simp))
    have hz := c.fixed_one hp zp (hits_iff.mp xz).2.symm (fixed z (by simp))
    rcases alt.order xa col with h|h
    · exact h.2 z zm hz
    · exact h.1 y ym hy
  rcases mem_union.mp tm with tb|tc
  · exact impossible (g.parts.in_view g.crit xa tb col)
  · exact impossible (g.parts.flip.in_view g.crit xa tc col)

end Erdos917.Profile
