import Erdos917.MissCommon

/-!
# One reserve of excess cost for all common fourth anchors
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {a b c x z : V} {P : ℝ}

noncomputable def hiddenReserve (F : SimpleGraph V) (a b c : V) (P : ℝ) :=
  ∑ z ∈ missesThree F a b c, (cost F 4 z - P)

theorem hiddenReserve_nonneg (hp : ∀ z ∈ missesThree F a b c, P ≤ cost F 4 z) :
    0 ≤ hiddenReserve F a b c P :=
  sum_nonneg fun z hz => sub_nonneg.mpr (hp z hz)

theorem AnchorTriple.terminal_bill (t : AnchorTriple F a b c) (crit : EdgeCritical G 5)
    (pair : Coupled G F) (le : F ≤ G) (hx : x ∈ common3 F a b c)
    (hz : z ∈ terminals G F (fourAt a b c x)) :
    9 * ((Fintype.card V : ℝ) + 2) - 5 * (cost F 4 a + cost F 4 b + cost F 4 c) -
      P - 5 * cost F 4 x ≤ cost F 4 z - P := by
  obtain ⟨ax,bx,cx⟩ := mem_common3.mp hx
  have g := terminal_cost crit pair le (fourAt_clique t ax bx cx) hz
  rw [Fin.sum_univ_four] at g
  change 9 * Fintype.card V ≤
    5 * (lack F a + lack F b + lack F c + lack F x) + lack F z + 28 at g
  have h : 9 * (Fintype.card V : ℝ) ≤
      5 * (lack F a + lack F b + lack F c + lack F x : ℝ) + lack F z + 28 :=
    by exact_mod_cast g
  unfold cost
  linarith only [h]

theorem AnchorTriple.terminal_reserve (t : AnchorTriple F a b c) (crit : EdgeCritical G 5)
    (pair : Coupled G F) (le : F ≤ G) (hp : ∀ z ∈ missesThree F a b c, P ≤ cost F 4 z)
    (hx : x ∈ common3 F a b c) :
    (terminals G F (fourAt a b c x)).card *
        (9 * ((Fintype.card V : ℝ) + 2) - 5 * (cost F 4 a + cost F 4 b + cost F 4 c) -
          P - 5 * cost F 4 x) ≤ hiddenReserve F a b c P := by
  have first := sum_le_sum fun z hz => t.terminal_bill (P := P) crit pair le hx (z := z) hz
  rw [sum_const,nsmul_eq_mul] at first
  exact first.trans (sum_le_sum_of_subset_of_nonneg (t.terminals_three crit pair le hx)
    fun z hz _ => sub_nonneg.mpr (hp z hz))

theorem AnchorTriple.terminal_volume (t : AnchorTriple F a b c) (crit : EdgeCritical G 5)
    (pair : Coupled G F) (le : F ≤ G) (hx : x ∈ common3 F a b c) :
    5 * ((Fintype.card V : ℝ) + 2) - 3 * (cost F 4 a + cost F 4 b + cost F 4 c) -
      3 * cost F 4 x ≤ ((terminals G F (fourAt a b c x)).card : ℝ) := by
  obtain ⟨ax,bx,cx⟩ := mem_common3.mp hx
  have g := terminal_mass crit pair le (fourAt_clique t ax bx cx)
  rw [Fin.sum_univ_four] at g
  change 5 * Fintype.card V ≤ 3 * (lack F a + lack F b + lack F c + lack F x) +
    (terminals G F (fourAt a b c x)).card + 16 at g
  have h : 5 * (Fintype.card V : ℝ) ≤
      3 * (lack F a + lack F b + lack F c + lack F x : ℝ) +
      (terminals G F (fourAt a b c x)).card + 16 := by exact_mod_cast g
  unfold cost
  linarith only [h]


end Erdos917
