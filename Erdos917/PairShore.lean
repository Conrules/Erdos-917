import Erdos917.PairTangent
import Erdos917.ChainTriangle

/-!
# Applying two different four-clique bounds on the same shore

The marked-edge inequality holds on original edges. The chain
inequality on retained edges includes the opposite overlap term.
Their difference supplies d in the surplus estimate.
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {a b c : V} {m i q : ℕ}

noncomputable def pairGain (F : SimpleGraph V) (b c : V) : ℝ :=
  cost F 4 b - (2*(Fintype.card V+2 : ℝ)+4*((overlap F b c : ℝ)+5))/7

theorem AnchorTriple.pair_weights (p : AnchorTriple F a b c) (crit : EdgeCritical G 5)
    (pair : Coupled G F) (le : F ≤ G)
    (minimum : ∀ z ∈ shore F a b c, cost F 4 a ≤ cost F 4 z) :
    PairWeights G F (shore F a b c) (fun z => cost F 4 z - cost F 4 a)
      (pairPrice F a b c) (pairGain F b c) := by
  refine ⟨fun z hz => sub_nonneg.mpr (minimum z hz),?_,?_⟩
  · intro x hx y hy xy
    obtain ⟨bx,cx⟩ := ((mem_shore F).mp hx).2.2
    obtain ⟨by',cy⟩ := ((mem_shore F).mp hy).2.2
    unfold pairPrice
    linarith only [marked_cost crit pair le p.bc bx cx by' cy xy]
  intro x hx y hy xy
  unfold pairPrice pairGain
  linarith only [p.chain_internal crit pair le hx hy xy]

theorem ShoreData.pair_tangent (s : ShoreData G F a (shore F a b c) m i q)
    (p : AnchorTriple F a b c) (crit : EdgeCritical G 5)
    (pair : Coupled G F) (le : F ≤ G)
    (minimum : ∀ z ∈ shore F a b c, cost F 4 a ≤ cost F 4 z)
    {B t r : ℝ} (one : 2*((shore F a b c).card : ℝ)-3*m ≤ B)
    (two : 2*(m : ℝ) ≤ B) (ht : 0 ≤ t) (hr : 0 ≤ r) :
    0 ≤ 4*r*((m : ℝ)^2 + t*(extraCost F (shore F a b c) (cost F 4 a) -
      m*pairPrice F a b c) - shoreArcs F (shore F a b c)) +
      (r*m+B-t*pairGain F b c)^2 := by
  unfold shoreArcs
  split
  · next big =>
      obtain ⟨I,hi,size⟩ := s.exactCover big
      obtain ⟨g,col⟩ := (shore_anchors p.ab p.ac p.bc).binary crit le pair.narrow
      obtain ⟨j,matchI⟩ := hi.matching col
      have len : (m : ℝ) + I.card = (shore F a b c).card := by
        rw [← size]
        exact_mod_cast card_sdiff_add_card_eq_card hi.sub
      have a₀ : 2*(I.card : ℝ) - (shore F a b c \ I).card ≤ B := by
        rw [size]
        linarith only [one,len]
      have b₀ : 2*((shore F a b c \ I).card : ℝ) ≤ B := by rwa [size]
      have bound := (p.pair_weights crit pair le minimum).tangent matchI le col a₀ b₀ ht hr
      rw [size] at bound
      exact bound
  rw [sub_zero]
  have pos := s.remaining p crit pair le minimum
  positivity

theorem ShoreData.pair_price (s : ShoreData G F a (shore F a b c) m i q)
    (p : AnchorTriple F a b c) (crit : EdgeCritical G 5)
    (pair : Coupled G F) (le : F ≤ G)
    (minimum : ∀ z ∈ shore F a b c, cost F 4 a ≤ cost F 4 z)
    {t r : ℝ} (ht : 0 ≤ t) (hr : 0 ≤ r) :
    0 ≤ 4*r*((m : ℝ)^2 + t*(extraCost F (shore F a b c) (cost F 4 a) -
      m*pairPrice F a b c) - shoreArcs F (shore F a b c)) +
      (r*m+2*((shore F a b c).card-m)-t*pairGain F b c)^2 := by
  have size : (q : ℝ) + m ≤ (shore F a b c).card := by exact_mod_cast s.size
  have fit : (m : ℝ) ≤ q := by exact_mod_cast s.cover.trans s.rank
  exact s.pair_tangent p crit pair le minimum
    (by linarith only [Nat.cast_nonneg (α := ℝ) m]) (by linarith only [size,fit]) ht hr

end Erdos917
