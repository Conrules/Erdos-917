import Erdos917.ChosenPayments
import Erdos917.ViewNeighborhood

/-!
# Common-neighbor ceilings with an adjustable lower price

A small reduction of the price paid at every vertex preserves the
four-fifths bound on the sum of that price and the common degree.
-/

namespace Erdos917.Accounts
open SimpleGraph Finset EdgeRows
open scoped Classical

variable {V : Type*} [Fintype V] {F G : SimpleGraph V}
    {a b c : V} {P σ D : ℝ}

def CenterLimit (G F : SimpleGraph V) (P : ℝ) : Prop :=
  ∀ x y, G.Adj x y → ((link F x y).card : ℝ)+P ≤ 0.8*Fintype.card V

theorem center_limit (scr : Screened G F)
    (low : totalCost F 4 < D*(Fintype.card V : ℝ)^2)
    (hp : ∀ x, P+σ*(Fintype.card V+2) ≤ cost F 4 x)
    (hs : 0 ≤ σ) (fit : 8*(D+0.0001) ≤ 8-(2.2-σ)^2) :
    CenterLimit G F P := by
  intro x y xy
  have price : 8*(totalCost F 4 + 0.0001*(Fintype.card V : ℝ)^2) <
      (8-(2+(0.2-σ))^2)*(Fintype.card V : ℝ)^2 := by
    linarith only [low,mul_le_mul_of_nonneg_right fit (sq_nonneg (Fintype.card V : ℝ))]
  linarith only [scr.link_cap xy hp price,hs]

theorem CenterLimit.shore (cap : CenterLimit G F P) (t : AnchorTriple F a b c) (le : F ≤ G) :
    ((common3 F a b c).card : ℝ) + (Erdos917.shore F a b c).card + P ≤
      0.8*((Fintype.card V : ℝ)+2) := by
  have dis : Disjoint (common3 F a b c) (Erdos917.shore F a b c) := by
    simp only [Finset.disjoint_left,mem_common3,mem_shore]
    tauto
  have sub : common3 F a b c ∪ Erdos917.shore F a b c ⊆ link F b c := by
    intro x hx
    rcases mem_union.mp hx with h | h
    · exact mem_link.mpr (mem_common3.mp h).2
    exact mem_link.mpr ((mem_shore F).mp h).2.2
  have count := card_le_card sub
  rw [card_union_of_disjoint dis] at count
  have bound : ((common3 F a b c).card : ℝ)+(Erdos917.shore F a b c).card ≤
      (link F b c).card := by exact_mod_cast count
  linarith only [bound,cap b c (le t.bc)]

end Erdos917.Accounts