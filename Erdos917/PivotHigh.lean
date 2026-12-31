import Erdos917.PivotGap

/-!
# The high-cost vertices forced by a cheapest neighbor
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] {F : SimpleGraph V} {a b c x y p : V} {t : ℝ}

theorem pivotMass_mono {S T : Finset V} (inc : S ⊆ T) :
    pivotMass F a b c S ≤ pivotMass F a b c T :=
  sum_le_sum_of_subset_of_nonneg inc (fun _ _ _ => le_max_right _ _)

theorem pivotMass_split (F : SimpleGraph V) (a b c : V) :
    pivotMass F a b c (absent F a) + pivotMass F a b c (outNbr F a) =
      pivotMass F a b c univ := by
  have disj : Disjoint (absent F a) (outNbr F a) :=
    Finset.disjoint_left.mpr fun x e d => (mem_absent F).mp e ((mem_outNbr F).mp d)
  have eq : absent F a ∪ outNbr F a = univ := by
    ext x
    simp only [mem_union,mem_absent,mem_outNbr,mem_univ,iff_true]
    exact or_iff_not_imp_left.mpr fun h => not_not.mp h
  unfold pivotMass
  rw [← sum_union disj,eq]

theorem pivot_pair_size (F : SimpleGraph V) (a b : V) :
    ((outNbr F a ∩ outNbr F b).card : ℝ) =
      Fintype.card V - cost F 4 a - cost F 4 b + overlap F a b + 8 := by
  have q : ((outNbr F a ∩ outNbr F b).card : ℝ) + lack F a + lack F b =
      Fintype.card V + (overlap F a b : ℝ) := by exact_mod_cast pair_count F a b
  unfold cost
  linarith only [q]

theorem PivotGap.size (g : PivotGap F a b p t) :
    ((outNbr F a ∩ outNbr F p).card : ℝ) =
      Fintype.card V - cost F 4 a - cost F 4 b + 8 + t + overlap F a p := by
  rw [pivot_pair_size,g.atMin]
  ring

theorem PivotGap.difference (g : PivotGap F a b p t) :
    max (t + overlap F a p - overlap F a b) 0 ≤
      (((outNbr F a ∩ outNbr F p) \ outNbr F b).card : ℝ) := by
  let Z := outNbr F a ∩ outNbr F p
  have inc : Z ∩ outNbr F b ⊆ outNbr F a ∩ outNbr F b :=
    fun x hx => mem_inter.mpr ⟨(mem_inter.mp (mem_inter.mp hx).1).1,(mem_inter.mp hx).2⟩
  have cnt : (Z.card : ℝ) ≤ ((Z \ outNbr F b).card : ℝ) +
      ((outNbr F a ∩ outNbr F b).card : ℝ) := by
    exact_mod_cast (show Z.card ≤ (Z \ outNbr F b).card + (outNbr F a ∩ outNbr F b).card by
      have eq := card_sdiff_add_card_inter Z (outNbr F b)
      have le := card_le_card inc
      omega)
  apply max_le _ (by positivity)
  unfold Z at cnt
  rw [g.size,pivot_pair_size] at cnt
  linarith only [cnt]


end Erdos917
