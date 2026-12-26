import Erdos917.ContactPoint
import Erdos917.MarkedTransfer

/-!
# Two lower bounds at every common neighbor

Use the contact set once with the three cover sizes and once with
the three inactive counts. In both estimates, for an observer in U
we may subtract one private neighbor for every other point of U.
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {a b c z : V}

theorem AnchorTriple.contact_prices (t : AnchorTriple F a b c)
    (crit : EdgeCritical G 5) (pair : Coupled G F) (le : F ≤ G)
    {m₁ b₁ q₁ m₂ b₂ q₂ m₃ b₃ q₃ : ℕ}
    (u₁ : ShoreData G F a (shore F a b c) m₁ b₁ q₁)
    (u₂ : ShoreData G F b (shore F b c a) m₂ b₂ q₂)
    (u₃ : ShoreData G F c (shore F c a b) m₃ b₃ q₃) (hz : z ∈ common3 F a b c) :
    (Fintype.card V + 2 : ℝ) -
      2*(cost F 4 a+cost F 4 b+cost F 4 c+(common3 F a b c).card-(Fintype.card V + 2 : ℝ)) -
      (m₁+m₂+m₃ : ℝ) + (common3 F a b c).card ≤ cost F 4 z ∧
    2*((common3 F a b c).card : ℝ) + (q₁+q₂+q₃ : ℝ) ≤ cost F 4 z := by
  have a₁ := u₁.hit_bound t crit pair.narrow le
  have a₂ := u₂.hit_bound t.rotate crit pair.narrow le
  have a₃ := u₃.hit_bound t.rotate.rotate crit pair.narrow le
  have count := t.contact_cost crit pair.narrow le hz
  have n := out_lack F z
  have s := ContactCount.sum_services t crit pair le
  have p := ContactCount.sum_inactive t crit pair.narrow le
  constructor
  · have raw : 3*Fintype.card V + 6 + (common3 F a b c).card ≤
        lack F z + 4 + 2*(lack F a + lack F b + lack F c + (common3 F a b c).card + 12) +
        m₁+m₂+m₃ := by omega
    have cast : 3*(Fintype.card V : ℝ) + 6 + (common3 F a b c).card ≤
        (lack F z : ℝ) + 4 + 2*(lack F a + lack F b + lack F c +
          (common3 F a b c).card + 12 : ℝ) + m₁+m₂+m₃ := by exact_mod_cast raw
    unfold cost
    linarith only [cast]
  unfold cost
  norm_cast
  omega

namespace Accounts
open Slots

structure ContactData (t : Data) : Prop extends Marked t where
  by_service : t.u*(t.n-2*(t.sum+t.u-t.n)-(t.a.m+t.b.m+t.d.m)+t.u-t.d.c) ≤ t.left
  by_inactive : t.u*(2*t.u+(t.a.q+t.b.q+t.d.q)-t.d.c) ≤ t.left

theorem contact_of_shores (h : GreedyTriangle F a b c) (crit : EdgeCritical G 5)
    (pair : Coupled G F) (le : F ≤ G) (low : totalCost F 4 < 0.398*(Fintype.card V : ℝ)^2)
    {m₁ b₁ q₁ m₂ b₂ q₂ m₃ b₃ q₃ : ℕ}
    (u₁ : ShoreData G F a (shore F a b c) m₁ b₁ q₁)
    (u₂ : ShoreData G F b (shore F b c a) m₂ b₂ q₂)
    (u₃ : ShoreData G F c (shore F c a b) m₃ b₃ q₃) :
    ContactData (graphData F a b c m₁ b₁ q₁ m₂ b₂ q₂ m₃ b₃ q₃) := by
  have prices := fun z hz => h.toAnchorTriple.contact_prices crit pair le u₁ u₂ u₃ (z := z) hz
  have first := h.nested_with fun z hz => (prices z hz).1
  have second := h.nested_with fun z hz => (prices z hz).2
  unfold shoreExtra at first second
  refine ⟨marked_of_shores h crit pair le low u₁ u₂ u₃,?_,?_⟩
  · simp only [Data.left,Data.base,Data.sum,graphData,side]
    rw [shore_swap F b c a]
    linarith only [first]
  · simp only [Data.left,Data.base,graphData,side]
    rw [shore_swap F b c a]
    linarith only [second]

end Accounts
end Erdos917
