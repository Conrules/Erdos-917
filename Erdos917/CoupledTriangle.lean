import Erdos917.CoupledCost
import Erdos917.ThreeShores

/-!
# Retained four-clique costs around a triangle

The correction in the four-clique bound only counts vertices
missing all four anchors. For the common neighborhood the same
correction is available, with favorable sign, in the total shore size.
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {a b c x y : V}

noncomputable def missesThree (F : SimpleGraph V) (a b c : V) :=
  univ.filter fun p => ¬F.Adj a p ∧ ¬F.Adj b p ∧ ¬F.Adj c p

@[simp] theorem mem_missesThree {p : V} : p ∈ missesThree F a b c ↔
    ¬F.Adj a p ∧ ¬F.Adj b p ∧ ¬F.Adj c p := by simp [missesThree]

theorem corrected_incidences (F : SimpleGraph V) (a b c : V) :
    2 * Fintype.card V + (missesThree F a b c).card = lack F a + lack F b + lack F c +
      (withAnchor F a b c).card + (withAnchor F b a c).card + (withAnchor F c a b).card +
      2 * (common3 F a b c).card := by
  have units : 2 * Fintype.card V = ∑ _ : V, (2 : ℕ) := by
    rw [sum_const,card_univ,smul_eq_mul,mul_comm]
  rw [units]
  simp only [lack,withAnchor,common3,missesThree,card_filter,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro p _
  by_cases ha : F.Adj a p <;> by_cases hb : F.Adj b p <;> by_cases hc : F.Adj c p <;>
    simp [ha,hb,hc]

theorem corrected_shores (F : SimpleGraph V) (a b c : V) :
    2 * (Fintype.card V : ℝ) + (missesThree F a b c).card ≤
      cost F 4 a + cost F 4 b + cost F 4 c +
      (shore F a b c).card + (shore F b a c).card + (shore F c a b).card +
      2 * ((common3 F a b c).card : ℝ) := by
  have h := corrected_incidences F a b c
  have p := withAnchor_le F a b c
  have q := withAnchor_le F b a c
  have r := withAnchor_le F c a b
  unfold cost
  norm_cast
  omega

theorem corrected_thresholds (F : SimpleGraph V) (a b c : V) :
    4 * (Fintype.card V : ℝ) - 3 * (cost F 4 a + cost F 4 b + cost F 4 c) -
      4 * ((common3 F a b c).card : ℝ) + 2 * (missesThree F a b c).card ≤
      thresholds F a b c := by
  have low (u v w : V) :
      2 * ((shore F u v w).card : ℝ) - cost F 4 u ≤ threshold F u v w := le_max_right _ _
  unfold thresholds
  linarith only [corrected_shores F a b c,low a b c,low b a c,low c a b]

theorem AnchorTriple.coupled_cost (t : AnchorTriple F a b c) (crit : EdgeCritical G 5)
    (pair : Coupled G F) (le : F ≤ G)
    (ax : F.Adj a x) (bx : F.Adj b x) (cx : F.Adj c x) :
    5 * (Fintype.card V : ℝ) ≤
      3 * (cost F 4 a + cost F 4 b + cost F 4 c + cost F 4 x) +
      (missesThree F a b c).card := by
  have pay := coupled_four_cost crit pair le (fourAt_clique t ax bx cx)
  rw [Fin.sum_univ_four] at pay
  change 5 * Fintype.card V ≤ 3 * (lack F a + lack F b + lack F c + lack F x) +
    (missesFour F (fourAt a b c x)).card + 24 at pay
  have sub : missesFour F (fourAt a b c x) ⊆ missesThree F a b c := by
    intro p hp
    have no := mem_missesFour.mp hp
    exact mem_missesThree.mpr ⟨no 0,no 1,no 2⟩
  have count := card_le_card sub
  unfold cost
  norm_cast
  omega

theorem AnchorTriple.coupled_internal (t : AnchorTriple F a b c) (crit : EdgeCritical G 5)
    (pair : Coupled G F) (le : F ≤ G)
    (hx : x ∈ shore F a b c) (hy : y ∈ shore F a b c) (xy : F.Adj x y) :
    5 * (Fintype.card V : ℝ) ≤
      3 * (cost F 4 b + cost F 4 c + cost F 4 x + cost F 4 y) + overlap F b c := by
  have ex := ((mem_shore F).mp hx).2.2
  have ey := ((mem_shore F).mp hy).2.2
  have r : AnchorTriple F b c x := ⟨t.bc,ex.1,ex.2⟩
  have sub : missesThree F b c x ⊆ absent F b ∩ absent F c := by
    intro p hp
    obtain ⟨u,w,_⟩ := mem_missesThree.mp hp
    exact mem_inter.mpr ⟨(mem_absent F).mpr u,(mem_absent F).mpr w⟩
  exact (r.coupled_cost crit pair le ey.1 ey.2 xy).trans
    (add_le_add (le_refl _) (Nat.cast_le.mpr (card_le_card sub)))

end Erdos917
