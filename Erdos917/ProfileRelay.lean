import Erdos917.ProfileBallots

/-!
# A path of three edges controls a reversed color at its last vertex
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

/-- A contact in B and two successive neighbors for each vertex of U. -/
structure Relays (G : SimpleGraph V) (B U R : Finset V) (c₁ c₂ c₃ : V → V) : Prop where
  source : ∀ v ∈ U, c₁ v ∈ B
  first : ∀ v ∈ U, c₁ v ∈ R
  next : ∀ v ∈ U, c₂ v ∈ R
  last : ∀ v ∈ U, c₃ v ∈ R
  step : ∀ v ∈ U, G.Adj (c₁ v) (c₂ v)
  turn : ∀ v ∈ U, G.Adj (c₂ v) (c₃ v)
  endAt : ∀ v ∈ U, G.Adj (c₃ v) v

theorem alternate_at (c : Dye G x y r f) (adj : G.Adj u v)
    (ok : G.Adj v x ∧ Follows G x y f v) (col : f u = 2) : f v = 1 := by
  refine (ok.2.1 ok.1).resolve_right fun e => ?_
  exact c.diff adj (by rw [col]; decide) (col.trans e.symm)

theorem alternate_back (c : Dye G x y r f) (adj : G.Adj u v)
    (ok : G.Adj v x ∧ Follows G x y f v) (col : f u = 1) : f v = 2 := by
  refine (ok.2.1 ok.1).resolve_left fun e => ?_
  exact c.diff adj (by rw [col]; decide) (col.trans e.symm)

def checkedAt (G : SimpleGraph V) (F : V → V → V → Fin 5) (v : V) (e : V × V) :=
  G.Adj v e.1 ∧ Follows G e.1 e.2 (F e.1 e.2) v

theorem Relays.exclude (d : Relays G B U R c₁ c₂ c₃) (m : v ∈ U)
    (c : Dye G e.1 e.2 r (F e.1 e.2)) (col : ∀ w ∈ B, F e.1 e.2 w ≠ 1)
    (a : checkedAt G F (c₁ v) e) (b : checkedAt G F (c₂ v) e)
    (k : checkedAt G F (c₃ v) e) : ¬reversedAt G F v e := by
  have h := (a.2.1 a.1).resolve_left (col _ (d.source v m))
  have h' := alternate_at c (d.step v m) b h
  have t := alternate_back c (d.turn v m) k h'
  intro bad
  exact c.diff (d.endAt v m) (by rw [t]; decide) (t.trans bad.2.symm)

end Erdos917.Profile
