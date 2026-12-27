import Erdos917.ChainCost
import Erdos917.ReserveTriangle

/-!
# Applying the chain bound inside the common neighborhood

The only correction counts vertices missing all three anchors.
We use the same order and overlap shifts as the quadratic program.
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {a b c x y : V}

theorem AnchorTriple.chain_cost (t : AnchorTriple F a b c) (crit : EdgeCritical G 5)
    (pair : Coupled G F) (le : F ≤ G)
    (ax : F.Adj a x) (bx : F.Adj b x) (cx : F.Adj c x) :
    12 * ((Fintype.card V : ℝ) + 2) ≤
      7 * (cost F 4 a + cost F 4 b + cost F 4 c + cost F 4 x) +
      4 * ((missesThree F a b c).card + 5 : ℝ) := by
  have pay := chain_four_cost crit pair le (fourAt_clique t ax bx cx)
  rw [Fin.sum_univ_four] at pay
  change 12 * Fintype.card V ≤ 7 * (lack F a + lack F b + lack F c + lack F x) +
    4 * (missesFour F (fourAt a b c x)).card + 48 at pay
  have sub : missesFour F (fourAt a b c x) ⊆ missesThree F a b c := by
    intro p hp
    have no := mem_missesFour.mp hp
    exact mem_missesThree.mpr ⟨no 0,no 1,no 2⟩
  have count := card_le_card sub
  unfold cost
  norm_cast
  omega

theorem AnchorTriple.chain_internal (t : AnchorTriple F a b c) (crit : EdgeCritical G 5)
    (pair : Coupled G F) (le : F ≤ G)
    (hx : x ∈ shore F a b c) (hy : y ∈ shore F a b c) (xy : F.Adj x y) :
    12 * ((Fintype.card V : ℝ) + 2) ≤
      7 * (cost F 4 b + cost F 4 c + cost F 4 x + cost F 4 y) +
      4 * ((overlap F b c : ℝ)+5) := by
  have ex := ((mem_shore F).mp hx).2.2
  have ey := ((mem_shore F).mp hy).2.2
  have r : AnchorTriple F b c x := ⟨t.bc,ex.1,ex.2⟩
  have sub : missesThree F b c x ⊆ absent F b ∩ absent F c := by
    intro p hp
    obtain ⟨u,w,_⟩ := mem_missesThree.mp hp
    exact mem_inter.mpr ⟨(mem_absent F).mpr u,(mem_absent F).mpr w⟩
  have bound : ((missesThree F b c x).card : ℝ) ≤ overlap F b c :=
    Nat.cast_le.mpr (card_le_card sub)
  linarith only [r.chain_cost crit pair le ey.1 ey.2 xy,bound]

namespace Accounts

def ChainPayment (t : Data) (w : ℝ) : Prop :=
  t.u*(12*t.n - 7*t.sum - 4*t.z - 7*t.d.c) ≤ 7*w

theorem chain_payment (p : AnchorTriple F a b c) (crit : EdgeCritical G 5)
    (pair : Coupled G F) (le : F ≤ G) (m₁ b₁ q₁ m₂ b₂ q₂ m₃ b₃ q₃ : ℕ) :
    ChainPayment (graphData F a b c m₁ b₁ q₁ m₂ b₂ q₂ m₃ b₃ q₃)
      (extraCost F (common3 F a b c) (cost F 4 c)) := by
  have pay := reserve_cost (r := cost F 4 c) (A := common3 F a b c)
      (s := (12*(Fintype.card V+2 : ℝ)-4*((missesThree F a b c).card+5 : ℝ))/7 -
        (cost F 4 a+cost F 4 b+cost F 4 c)) F (by
        intro z hz
        obtain ⟨az,bz,cz⟩ := mem_common3.mp hz
        linarith only [p.chain_cost crit pair le az bz cz])
  simp only [ChainPayment,Data.sum,graphData,side]
  linarith only [pay]

end Accounts
end Erdos917