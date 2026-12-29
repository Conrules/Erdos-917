import Erdos917.FanTariff

/-!
# Pricing a matching edge and a common neighbor separately
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {a b c x y : V}
    {A B C D Q P W R I J : Finset V} {i j k : ℕ} {Z H T L M s t α β r w d u : ℝ}

variable {K : Finset V}

theorem FanTariff.pair (p : FanTariff G F b D K α d r s)
    (hx : x ∈ outNbr F b) (hy : y ∈ outNbr F b) (xy : G.Adj x y)
    (low : 1 ≤ r*(cost F 4 x+cost F 4 y-α-d)) :
    1 ≤ fanValue F D K α d r s x+fanValue F D K α d r s y := by
  obtain ⟨nx,cx,hx',lx,_⟩ := p.basic hx
  obtain ⟨ny,cy,hy',ly,_⟩ := p.basic hy
  by_cases dx : x ∈ D
  · by_cases dy : y ∈ D
    · by_cases kx : x ∈ K
      · exact (cx kx).trans (le_add_of_nonneg_right ny)
      have ky : y ∈ K := Classical.byContradiction fun no => p.quiet x dx kx y dy no xy
      exact (cy ky).trans (le_add_of_nonneg_left nx)
    linarith only [hx',ly dy,low]
  linarith only [hy',lx dx,low]

theorem FanTariff.marked (p : FanTariff G F b D K α d r s)
    (crit : EdgeCritical G 5) (scr : Screened G F)
    (ba : F.Adj b a) (ax : F.Adj a x) (ay : F.Adj a y)
    (hx : x ∈ outNbr F b) (hy : y ∈ outNbr F b) (xy : G.Adj x y)
    (rate : 1 ≤ r*(2*(Fintype.card V+2)-2*cost F 4 a-cost F 4 b-α-d)) :
    1 ≤ fanValue F D K α d r s x+fanValue F D K α d r s y := by
  apply p.pair hx hy xy
  have pay := marked_cost crit scr.toCoupled scr.le ba.symm ax
    ((mem_outNbr F).mp hx) ay ((mem_outNbr F).mp hy) xy
  exact rate.trans (mul_le_mul_of_nonneg_left (by linarith only [pay]) p.lower)

theorem FanTariff.four (p : FanTariff G F b D K α d r s)
    (crit : EdgeCritical G 5) (scr : Screened G F)
    (tr : AnchorTriple F a b c) (hx : x ∈ common3 F a b c)
    (left : 4 ≤ r*(1.6*(Fintype.card V+2)-cost F 4 a-cost F 4 b-cost F 4 c-α))
    (right : 4 ≤ s*(1.6*(Fintype.card V+2)-cost F 4 a-cost F 4 b-cost F 4 c-d)) :
    4 ≤ fanValue F D K α d r s x := by
  obtain ⟨ax,bx,cx⟩ := mem_common3.mp hx
  have h := tr.shifted_cost_16 crit scr.narrow scr.le ax bx cx
  obtain ⟨_,_,_,lo,hi⟩ := p.basic ((mem_outNbr F).mpr bx)
  by_cases inD : x ∈ D
  · exact right.trans ((mul_le_mul_of_nonneg_left (by linarith only [h])
      (p.lower.trans p.rates)).trans (hi inD))
  exact left.trans ((mul_le_mul_of_nonneg_left (by linarith only [h])
    p.lower).trans (lo inD))

end Erdos917
