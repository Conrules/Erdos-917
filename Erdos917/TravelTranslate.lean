import Erdos917.TravelGrid

/-!
# Allowing error in the translate and several grid points per vertex
-/

namespace Erdos917.TraceFit.Travel
open Finset SimpleGraph
open scoped Classical

open Cube

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {D : Type*} [Fintype D] {L t : ℕ} {h : ℝ}

variable {A M Ω : Type*} [AddCommGroup A] [AddCommGroup M]
    {π : E →+ A} {j : M →+ A} {g : ℕ → D → E}
    {p : ℕ → Ω → M} {σ : ℕ → Ω → D → ℚ} {r : ℝ}

variable [Fintype M] [Fintype Ω] {V : Type*} {G : SimpleGraph V}
    {X Y : Finset V} {P Q : V → V → Prop} {z w : M → V}
    {s : ℝ} {δ : A} {l k : ℕ}


/-- For k choices of the sign parameter, the full displacement is
the desired group element up to a lift of norm at most s. -/
def Hits (π : E →+ A) (j : M →+ A) (p : ℕ → Ω → M)
    (t k : ℕ) (δ : A) (s : ℝ) : Prop :=
  k ≤ (univ.filter (fun u => ∃ y, j (displacement p t u) = δ + π y ∧ ‖y‖ ≤ s)).card

def Neighbors (G : SimpleGraph V) (X : Finset V) (P : V → V → Prop)
    (z : M → V) (π : E →+ A) (j : M →+ A) (δ : A) (r : ℝ) (l : ℕ) : Prop :=
  ∀ a x, x ∈ X → G.Adj a x → P a x →
    l ≤ (univ.filter (fun m => z m = x ∧
      ∀ b, z b ∈ X → ∀ e : E, ‖e‖ ≤ r → j b = j m - δ + π e →
        z b ≠ x ∧ G.Adj a (z b))).card

omit [NormedSpace ℝ E] in
theorem Hits.enough (hit : Hits π j p t k δ s)
    (nb : Neighbors G X P z π j δ (r+s) l) :
    Enough G X P (fun c : M × Ω => z c.1) π (fun i c => j (track p t i c)) t (l*k) r := by
  intro a x hx ax ok
  apply (Nat.mul_le_mul (nb a x hx ax ok) hit).trans
  rw [← card_product]
  apply card_le_card
  intro c hc
  obtain ⟨hm,hu⟩ := mem_product.mp hc
  obtain ⟨_,eq,test⟩ := mem_filter.mp hm
  obtain ⟨_,y,d,small⟩ := mem_filter.mp hu
  refine mem_filter.mpr ⟨mem_univ _,eq,?_⟩
  intro b hb u bound hpos
  refine test b.1 hb (u-y) ((norm_sub_le _ _).trans (add_le_add bound small)) ?_
  simp only [track_end,track_zero,map_sub,d] at hpos
  rw [hpos,map_sub]
  abel

end Erdos917.TraceFit.Travel
