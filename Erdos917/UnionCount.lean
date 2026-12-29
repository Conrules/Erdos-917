import Erdos917.CenterLimit

/-!
# The union of the two neighborhoods inside one test set

A common neighbor in the test set contributes only once. The only
information needed outside the set is a cap for the common degree.
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

open EdgeRows

variable {V : Type*} [Fintype V] {F : SimpleGraph V} {x y : V}
    {W : Finset V} {e : V → ℝ} {d r v : ℝ}

theorem neighbor_union_count (F : SimpleGraph V) (x y : V) (W : Finset V) :
    (Fintype.card V : ℝ)+8+W.card ≤ cost F 4 x+cost F 4 y+(link F x y).card+
      (W.filter fun z => F.Adj x z ∨ F.Adj y z).card := by
  let R := W.filter fun z => F.Adj x z ∨ F.Adj y z
  let A := absent F x
  let B := absent F y
  have eq : A ∪ B ∪ link F x y = univ := by
    ext z
    simp only [A,B,mem_union,mem_link,mem_absent,mem_univ,iff_true]
    tauto
  have sub : W ⊆ R ∪ (A ∩ B) := by
    intro z hz
    simp only [A,B,R,mem_union,mem_inter,mem_absent,mem_filter,hz,true_and]
    tauto
  have full := card_union_le (A ∪ B) (link F x y)
  rw [eq,card_univ] at full
  have part := (card_le_card sub).trans (card_union_le _ _)
  have split := card_union_add_card_inter A B
  have raw : Fintype.card V + W.card ≤ lack F x + lack F y + (link F x y).card + R.card := by
    change _ ≤ A.card + B.card + _ + _
    omega
  have cast : (Fintype.card V : ℝ)+W.card ≤
      (lack F x : ℝ)+lack F y+(link F x y).card+R.card := by exact_mod_cast raw
  unfold cost
  unfold R at cast
  linarith only [cast]

theorem neighbor_union_pay (non : ∀ z ∈ W, 0 ≤ e z)
    (count : d ≤ (Fintype.card V : ℝ)+8+W.card-
      (cost F 4 x+cost F 4 y+(link F x y).card)+v)
    (price : ∀ z ∈ W, F.Adj x z ∨ F.Adj y z → r ≤ e z+v) (low : v ≤ r) :
    (d-v)*(r-v) ≤ ∑ z ∈ W, e z := by
  let R := W.filter fun z => F.Adj x z ∨ F.Adj y z
  have size : d-v ≤ (R.card : ℝ) := by
    unfold R
    linarith only [count,neighbor_union_count F x y W]
  have amt : ∑ _z ∈ R, (r-v) ≤ ∑ z ∈ R, e z := by
    apply sum_le_sum
    intro z hz
    obtain ⟨hz,h⟩ := mem_filter.mp hz
    linarith only [price z hz h]
  rw [sum_const,nsmul_eq_mul] at amt
  exact (mul_le_mul_of_nonneg_right size (sub_nonneg.mpr low)).trans
    (amt.trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun z hz _ => non z hz))

end Erdos917
