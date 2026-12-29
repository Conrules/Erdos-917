import Erdos917.CubeSigned

/-!
# A finite covering criterion for antipodal neighborhoods on a sphere
-/

namespace Erdos917.TraceFit.Cube
open Finset
open scoped Classical

variable {D : Type*} [Fintype D] {k : ℕ} {f : ℕ → ℚ}

open SimpleGraph

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {r t B δ ε : ℝ} {u v x y : E}

variable {V I C : Type*} [Fintype I] [Fintype C] {G : SimpleGraph V}
    {X Y : Finset V} {P Q : V → V → Prop} {L R : ℕ}
    {z : C → V} {block : C → I} {σ : C → D → ℚ} {p x : V} {c : C}

/-- Each requested witness covers the points near the antipode of its vertex. -/
def Opposite (G : SimpleGraph V) (X : Finset V) (P : V → V → Prop)
    (e : V → E) (δ : ℝ) : Prop :=
  ∀ p x, x ∈ X → G.Adj p x → P p x →
    ∀ y ∈ X, ‖e x+e y‖ ≤ δ → G.Adj p y

structure SphereCover (X : Finset V) (e : V → E) (z : C → V)
    (block : C → I) (σ : C → D → ℚ) (g : I → D → E) (dir : C → E)
    (rad : C → ℝ) (k L : ℕ) (B ε δ : ℝ) : Prop where
  signs : ∀ c, Signs (σ c)
  unit : ∀ x ∈ X, ‖e x‖ = 1
  small : δ < 2
  unique : ∀ b c, block c = block b → σ c = σ b → b = c
  bound : ∀ i, Short (g i) L B
  atUnit : ∀ b, ‖dir b‖ = 1
  pos : ∀ b, 0 ≤ rad b
  scale : ∀ b, signed (g (block b)) (σ b) = rad b • dir b
  round : ∀ b, z b ∈ X → ‖e (z b)-dir b‖ ≤ ε
  many : ∀ x ∈ X, k ≤ (univ.filter fun c =>
             z c = x ∧ 0 < rad c ∧ 4*B ≤ rad c*(δ-2*ε)).card

variable {e : V → E} {g : I → D → E} {dir : C → E} {rad : C → ℝ}

omit [Fintype I] in
theorem SphereCover.samples (h : SphereCover X e z block σ g dir rad k L B ε δ)
    (base : Opposite G X P e δ) : Samples G X P z block σ k L := by
  refine ⟨h.signs,fun p x hx px ok => (h.many x hx).trans (card_le_card ?_)⟩
  intro c hc
  obtain ⟨_,eq,pos,pay⟩ := mem_filter.mp hc
  refine mem_filter.mpr ⟨mem_univ _,eq,σ c,L,h.signs c,.inl ⟨rfl,le_rfl⟩,?_⟩
  intro b ib hb cond
  rcases cond with same | near
  · have bc := h.unique b c ib same
    exact ⟨by rwa [bc,eq],fun _ => bc⟩
  have rev : signed (g (block c)) (σ b) = rad b • dir b := by
    rw [ib,h.scale]
  have close : ‖e x+e (z b)‖ ≤ δ := by
    have fits := (h.bound (block c)).transfer (h.signs c) (h.signs b) near
      (h.atUnit c) (h.atUnit b) pos (h.pos b) (h.scale c) rev
      (h.round c (eq.symm ▸ hx)) (h.round b hb) pay
    rwa [eq] at fits
  refine ⟨base p x hx px ok (z b) hb close,fun hit => ?_⟩
  have ne := antipodal_ne (h.unit x hx) close h.small
  exact (ne (congrArg e hit)).elim

end Erdos917.TraceFit.Cube
