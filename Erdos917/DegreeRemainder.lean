import Erdos917.LocalTangent
import Erdos917.LocalWeight

/-!
# A simultaneous degree bound from the unmatched-point charge

Take a vertex of largest retained degree in the shore. The private
neighbor estimate controls the excess in that degree by the slack
left after the original matching has been charged.
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

theorem degree_remainder {x m p L : ℝ} (hp : 0 ≤ p) (hl : 0 ≤ L)
    (pay : m+p < x → (x-m)*(x-m-p) ≤ L) :
    ∃ R : ℝ, 0 ≤ R ∧ 2*x ≤ 2*m+p+R ∧ R^2 ≤ p^2+4*L := by
  rcases le_or_gt x (m+p) with h | h
  · exact ⟨p,hp,by linarith only [h],by linarith only [hl]⟩
  exact ⟨2*x-2*m-p,by linarith only [h,hp],by linarith,by linarith only [pay h]⟩

theorem spread_square {X R U v : ℝ} (bd : R^2 ≤ U) (hv : 0 ≤ v) :
    v*(X+R)^2 ≤ (1+v)*(v*X^2+U) := by
  linarith only [sq_nonneg (v*X-R),mul_le_mul_of_nonneg_left bd
    (show 0 ≤ 1+v by positivity)]

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {a b c : V} {m i q : ℕ}
    {I : Finset V} {f : V → V}

theorem CoverMatch.degree_remainder (s : CoverMatch G (shore F a b c) I f)
    (p : AnchorTriple F a b c) (crit : EdgeCritical G 5)
    (pair : Coupled G F) (le : F ≤ G)
    (minimum : ∀ z ∈ shore F a b c, cost F 4 a ≤ cost F 4 z)
    (h : ShoreData G F a (shore F a b c) m i q) (size : (shore F a b c \ I).card = m)
    (big : 3 ≤ (shore F a b c).card) :
    let A := shore F a b c
    let P := cost F 4 a - A.card
    let L := extraCost F A (cost F 4 a)-m*pairPrice F a b c
    ∃ R : ℝ, 0 ≤ R ∧ R^2 ≤ P^2+4*L ∧
      ∀ x ∈ A \ I, 2*((A.filter (F.Adj x)).card : ℝ) ≤ 2*(m : ℝ)+P+R := by
  intro A P L
  obtain ⟨z,hz,high⟩ := A.exists_max_image (fun x => (A.filter (F.Adj x)).card)
    (card_pos.mp (show 0 < A.card by unfold A; omega))
  have hp : 0 ≤ P := by
    unfold P A
    linarith only [shore_margin F a b c]
  have hl : 0 ≤ L := h.remaining p crit pair le minimum
  obtain ⟨R,hR,hz',pay⟩ := Erdos917.degree_remainder hp hl
      (s.unmatched_charge p crit pair le minimum size hz)
  refine ⟨R,hR,pay,?_⟩
  intro x hx
  exact le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
    (high x (mem_sdiff.mp hx).1)) (by norm_num)) hz'

end Erdos917
