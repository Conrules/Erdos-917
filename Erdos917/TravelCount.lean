import Erdos917.TravelBlocks

/-!
# Bridge bounds from terminal sets of successive cube moves
-/

namespace Erdos917.TraceFit.Travel
open Finset SimpleGraph
open scoped Classical

open Cube

variable {C I D : Type*} [Fintype C] [Fintype I] [Fintype D]
  {block : ℕ → C → I} {σ : ℕ → C → D → ℚ} {L t : ℕ}


variable {V : Type*} {G : SimpleGraph V} {X Y : Finset V} {P Q : V → V → Prop}
  {z : C → V} {k : ℕ}

/-- For a chosen occurrence, every path ends away from its own vertex.
Only the terminal occurrences in the test set need to be neighbors. -/
def Ends (G : SimpleGraph V) (X : Finset V) (z : C → V)
    (block : ℕ → C → I) (σ : ℕ → C → D → ℚ) (t L : ℕ) (p x : V) (c : C) : Prop :=
  z c = x ∧ ∀ b, z b ∈ X → Walk (jump block σ L) c t b → z b ≠ x ∧ G.Adj p (z b)

def Route (G : SimpleGraph V) (X : Finset V) (P : V → V → Prop) (z : C → V)
    (block : ℕ → C → I) (σ : ℕ → C → D → ℚ) (t L k : ℕ) : Prop :=
  Valid block σ t ∧ ∀ p x, x ∈ X → G.Adj p x → P p x →
    k ≤ (univ.filter (Ends G X z block σ t L p x)).card

theorem Route.repeated (h : Route G X P z block σ t L k) (hd : L < Fintype.card D) :
    Repeated G X P z (codes block σ t L) k := by
  apply repeated_of_count
  intro p x hx px ok
  refine (h.2 p x hx px ok).trans (card_le_card ?_)
  intro c hc
  obtain ⟨_,eq,last⟩ := mem_filter.mp hc
  obtain ⟨a,ha⟩ := travel h.1 hd c
  have nloop : ¬ Walk (jump block σ L) c t c :=
    fun w => (last c (eq.symm ▸ hx) w).1 eq
  refine mem_filter.mpr ⟨mem_univ _,eq,a,(ha _ nloop).trans (if_pos rfl),fun b hb nz => ?_⟩
  by_cases r : Walk (jump block σ L) c t b
  · exact ⟨(last b hb r).2,fun e => ((last b hb r).1 e).elim⟩
  have e : c = b := by
    by_contra hn
    exact nz ((ha _ r).trans (if_neg hn))
  exact ⟨by rw [← e,eq];exact px,fun _ => e.symm⟩

theorem Route.count {w : C → V} {B : ℕ → C → I} {τ : ℕ → C → D → ℚ}
    (h : Route G X P z block σ t L k) (g : Route G Y Q w B τ t L k)
    (hd : L < Fintype.card D) (hk : 0 < k) :
    (pairs G X Y P Q).card * k ≤
      (X.card + Y.card) * (t * (Fintype.card I * (tail D (band (Fintype.card D) L)).card)) := by
  simpa only [Fintype.card_prod,Fintype.card_fin,Fintype.card_coe]
    using (h.repeated hd).same (g.repeated hd) hk rfl

end Erdos917.TraceFit.Travel
