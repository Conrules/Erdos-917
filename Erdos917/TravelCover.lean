import Erdos917.TravelFrame

/-!
# A bridge bound for covered translates in an additive quotient
-/

namespace Erdos917.TraceFit.Travel
open Finset SimpleGraph
open scoped Classical

open Cube

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {D : Type*} [Fintype D] {L t : ℕ} {h : ℝ}

variable {C I A : Type*} [AddCommGroup A]
  {block : ℕ → C → I} {σ : ℕ → C → D → ℚ}
  {g : ℕ → D → E} {π : E →+ A} {base : ℕ → I → A} {pos : ℕ → C → A}
  {c b : C} {r : ℝ}


variable [Fintype I] [Fintype C] {V : Type*} {G : SimpleGraph V}
  {X Y : Finset V} {P Q : V → V → Prop} {z w : C → V} {k : ℕ}

/-- On a useful occurrence the whole projected ball about the initial
position is allowed, as tested against the final positions. -/
def Covered (G : SimpleGraph V) (X : Finset V) (z : C → V)
    (π : E →+ A) (pos : ℕ → C → A) (t : ℕ) (r : ℝ) (p x : V) (c : C) : Prop :=
  z c = x ∧ ∀ b, z b ∈ X → ∀ u : E, ‖u‖ ≤ r → pos t b = pos 0 c + π u →
    z b ≠ x ∧ G.Adj p (z b)

def Enough (G : SimpleGraph V) (X : Finset V) (P : V → V → Prop) (z : C → V)
    (π : E →+ A) (pos : ℕ → C → A) (t k : ℕ) (r : ℝ) : Prop :=
  ∀ p x, x ∈ X → G.Adj p x → P p x →
    k ≤ (univ.filter (Covered G X z π pos t r p x)).card

omit [Fintype I] in
theorem Frame.route (f : Frame block σ g π base pos t) (a : Bound g t L h r)
    (e : Enough G X P z π pos t k r) :
    Route G X P z block σ t L k := by
  refine ⟨f.1,fun p x hx px ok => (e p x hx px ok).trans (card_le_card ?_)⟩
  intro c hc
  obtain ⟨_,on,off⟩ := mem_filter.mp hc
  refine mem_filter.mpr ⟨mem_univ _,on,fun b hb path => ?_⟩
  obtain ⟨u,eq,small⟩ := f.last a path
  exact off b hb u small eq

theorem Frame.density (f : Frame block σ g π base pos t) (bnd : Bound g t L h r)
    (e : Enough G X P z π pos t k r) (d : Enough G Y Q w π pos t k r)
    (hd : L < Fintype.card D) (hk : 0 < k) {a : ℕ}
    (fill : Fintype.card I * 2^Fintype.card D ≤ a*k*X.card)
    (eq : X.card = Y.card) (n : ℕ) :
    (pairs G X Y P Q).card * (L^2)^n ≤
      2*a*t*(4*n*Fintype.card D)^n*(X.card*Y.card) :=
  (f.route bnd e).density (f.route bnd d) hd hk fill eq n

end Erdos917.TraceFit.Travel
