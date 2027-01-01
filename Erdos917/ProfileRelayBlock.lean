import Erdos917.ProfileRelay
import Erdos917.ProfileShadeLoad

/-!
# Excluding an internal blocker using the same set of paths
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

/-- Missing columns plus the exceptional trace and the remaining
reversed vertices bound the degree of a vertex of color 1. -/
theorem relay_degree (c : Dye G e.1 e.2 r (F e.1 e.2))
    (hp : F e.1 e.2 p = 1)
    (covered : ∀ v ∈ hits G C p, F e.1 e.2 v ≠ 2 ∨ v ∈ U) :
    ((hits G C p).card:ℝ) ≤ (C.card:ℝ)-(hits G C e.1).card+r+
      (reversedSet G F U e).card := by
  have small := c.left.rare C
  rw [← offPair_card] at small
  have h : hits G C p ∩ hits G C e.1 ⊆
      offPair G C e.1 (F e.1 e.2) 1 2 ∪ reversedSet G F U e := by
    intro v m
    obtain ⟨vp,vx⟩ := mem_inter.mp m
    obtain ⟨vc,adj⟩ := hits_iff.mp vx
    by_cases eq : F e.1 e.2 v = 2
    · exact mem_union_right _ (mem_filter.mpr ⟨(covered _ vp).resolve_left
        (fun a => a eq),adj,eq⟩)
    refine mem_union_left _ (mem_filter.mpr ⟨vc,adj,?_⟩)
    intro a
    rcases mem_insert.mp a with a|a
    · exact c.diff (hits_iff.mp vp).2.symm (by rw [hp]; decide) (hp.trans a.symm)
    · exact eq (mem_singleton.mp a)
  have j := (card_le_card h).trans ((card_union_le _ _).trans
    (Nat.add_le_add small le_rfl))
  have t : ((hits G C p ∩ hits G C e.1).card:ℝ) ≤ (r:ℝ)+(reversedSet G F U e).card :=
    by exact_mod_cast j
  linarith only [t,meet_size (U := hits G C p) (W := hits G C e.1) hits_sub hits_sub]

theorem relay_cover (c : Dye G e.1 e.2 r (F e.1 e.2))
    (hp : F e.1 e.2 p = 1)
    (ord : ∀ v ∈ C \ Q, F e.1 e.2 v ≠ 2)
    (included : hits G Q p ⊆ U) :
    ((hits G C p).card:ℝ) ≤ (C.card:ℝ)-(hits G C e.1).card+r+
      (reversedSet G F U e).card := by
  apply relay_degree c hp
  intro v m
  by_cases h : v ∈ Q
  · exact .inr (included (hits_iff.mpr ⟨h,(hits_iff.mp m).2⟩))
  exact .inl (ord v (mem_sdiff.mpr ⟨hits_sub m,h⟩))

theorem Parts.relay_external (s : Parts G A B C O q θ r)
    (c : Dye G e.1 e.2 r (F e.1 e.2)) (hp : F e.1 e.2 p = 1)
    (ord : ∀ v ∈ C \ Q, F e.1 e.2 v ≠ 2)
    (included : p ∈ B → hits G Q p ⊆ U)
    (room : (C.card:ℝ)+(reversedSet G F U e).card ≤ A.card*q+(hits G C e.1).card) :
    p ∉ B := by
  intro pb
  linarith only [s.BC_degree pb,room,relay_cover c hp ord (included pb)]

end Erdos917.Profile
