import Erdos917.CubeBlocks

/-!
# Sampling a vertex several times in compatible Hamming regions
-/

namespace Erdos917.TraceFit.Cube
open Finset
open scoped Classical

variable {D : Type*} [Fintype D] {k : ℕ} {f : ℕ → ℚ}

open SimpleGraph

variable {V I C : Type*} [Fintype I] [Fintype C] {G : SimpleGraph V}
    {X Y : Finset V} {P Q : V → V → Prop} {L R : ℕ}
    {z : C → V} {block : C → I} {σ : C → D → ℚ} {p x : V} {c : C}

/-- A sample is useful either at its own center, or anywhere inside a
larger region. No other occurrence of x may lie in the chosen region
within this block. Only occurrences in the test set have to be checked. -/
def Useful (G : SimpleGraph V) (X : Finset V) (z : C → V)
    (block : C → I) (σ : C → D → ℚ) (L : ℕ) (p x : V) (c : C) : Prop :=
  z c = x ∧ ∃ (u : D → ℚ) (R : ℕ), Signs u ∧
    ((u = σ c ∧ L ≤ R) ∨ (2*L ≤ R ∧ region u (σ c) R)) ∧
    ∀ b, block c = block b → z b ∈ X → region u (σ b) R →
      G.Adj p (z b) ∧ (z b = x → b = c)

def Samples (G : SimpleGraph V) (X : Finset V) (P : V → V → Prop)
    (z : C → V) (block : C → I) (σ : C → D → ℚ) (k L : ℕ) : Prop :=
  (∀ b, Signs (σ b)) ∧ ∀ p x, x ∈ X → G.Adj p x → P p x →
    k ≤ (univ.filter (Useful G X z block σ L p x)).card

omit [Fintype C] in
theorem Useful.read (h : Useful G X z block σ L p x c) (sign : ∀ b, Signs (σ b))
    (hd : L < Fintype.card D) :
    Readable G X z (blockRows (band (Fintype.card D) L) block σ) p x c := by
  obtain ⟨eq,u,r,hu,hc,all⟩ := h
  let A := band (Fintype.card D) L
  have le : A.card ≤ L := band_size _ _
  rcases hc with ⟨eqc,lr⟩|⟨lr,hx⟩
  · subst u
    obtain ⟨a,diag,off⟩ := center_row (sign c) (le.trans_lt hd)
    refine block_read eq a diag fun b ib hb nz => all b ib hb ?_
    exact (off _ (sign b) nz).imp_right fun d => d.trans (le.trans lr)
  obtain ⟨a,diag,off⟩ := region_row hu (sign c) (le.trans_lt hd) (by omega) hx
  exact block_read eq a diag fun b ib hb nz => all b ib hb (off _ (sign b) nz)

theorem Samples.repeated (h : Samples G X P z block σ k L)
    (hd : L < Fintype.card D) :
    Repeated G X P z (blockRows (band (Fintype.card D) L) block σ) k := by
  apply repeated_of_count
  intro p x hx px ok
  refine (h.2 p x hx px ok).trans (card_le_card ?_)
  intro b hb
  exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hb).2.read h.1 hd⟩

end Erdos917.TraceFit.Cube
