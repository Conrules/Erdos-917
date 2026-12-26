import Erdos917.TriangleCounts
import Erdos917.ShoreInteractions
import Erdos917.Exterior
import Erdos917.ShoreDegree

/-!
# The excess on each shore

Keep the overlap of the two opposite anchors in the four-clique
inequality. The same coordinates apply to the common neighborhood.
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {a b c x y : V}

theorem AnchorTriple.shifted_four (t : AnchorTriple F a b c) (crit : EdgeCritical G 5)
    (pair : Coupled G F) (le : F ≤ G) (ax : F.Adj a x) (bx : F.Adj b x) (cx : F.Adj c x) :
    5 * (Fintype.card V + 2 : ℝ) ≤
      3 * (cost F 4 a + cost F 4 b + cost F 4 c + cost F 4 x) +
      ((missesThree F a b c).card + 5 : ℝ) := by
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

theorem AnchorTriple.shifted_edge (t : AnchorTriple F a b c) (crit : EdgeCritical G 5)
    (pair : Coupled G F) (le : F ≤ G)
    (hx : x ∈ shore F a b c) (hy : y ∈ shore F a b c) (xy : F.Adj x y) :
    5 * (Fintype.card V + 2 : ℝ) ≤
      3 * (cost F 4 b + cost F 4 c + cost F 4 x + cost F 4 y) + (overlap F b c + 5 : ℝ) := by
  have ex := ((mem_shore F).mp hx).2.2
  have ey := ((mem_shore F).mp hy).2.2
  have r : AnchorTriple F b c x := ⟨t.bc,ex.1,ex.2⟩
  have sub : missesThree F b c x ⊆ absent F b ∩ absent F c := by
    intro p hp
    obtain ⟨u,w,_⟩ := mem_missesThree.mp hp
    exact mem_inter.mpr ⟨(mem_absent F).mpr u,(mem_absent F).mpr w⟩
  exact (r.shifted_four crit pair le ey.1 ey.2 xy).trans
    (add_le_add (le_refl _) (add_le_add (Nat.cast_le.mpr (card_le_card sub)) le_rfl))

theorem AnchorTriple.shifted_payment (t : AnchorTriple F a b c) (crit : EdgeCritical G 5)
    (pair : Coupled G F) (le : F ≤ G)
    (minimum : ∀ z ∈ shore F a b c, cost F 4 a ≤ cost F 4 z)
    {w : ℝ} (pos : 0 < w)
    (limit : w ≤ 5 * (Fintype.card V + 2 : ℝ) - 3*(cost F 4 a + cost F 4 b + cost F 4 c)
      - (overlap F b c + 5 : ℝ) - 3*cost F 4 a) :
    2*w * internalArcs F (shore F a b c) ≤
      (6*cost F 4 a+w) * extraCost F (shore F a b c) (cost F 4 a) := by
  have pay := charge_by_degree F _ _ (show 0 < w / 3 by linarith only [pos])
    (cost_pos F (by norm_num : (0 : ℝ) ≤ 4) a) minimum
    (fun x hx y hy xy => by linarith only [t.shifted_edge crit pair le hx hy xy,limit])
    (fun x hx y hy xy => by linarith only [t.neighbor_cap crit pair.narrow le hx hy xy])
  linarith only [pay]

theorem ShoreData.estimate {m i q : ℕ} (h : ShoreData G F a (shore F a b c) m i q)
    (t : AnchorTriple F a b c) (crit : EdgeCritical G 5) (nar : Narrow G F) (le : F ≤ G) :
    (holes F (shore F a b c) (shore F b a c) : ℝ) +
      holes F (shore F a b c) (shore F c a b) + (common3 F a b c).card * (q : ℝ) +
      ((shore F a b c).card - (q : ℝ)) * ((shore F a b c).card - (q : ℝ) - m) -
      (shore F a b c).card * (cost F 4 a - (shore F a b c).card) ≤
    extraCost F (shore F a b c) (cost F 4 a) + internalArcs F (shore F a b c) := by
  let A := shore F a b c
  have out : ((A.card - q : ℕ) : ℝ) * (↑(A.card - q : ℕ) : ℝ) ≤
      holes F A (exterior F a b c) + (m : ℝ) * ↑(A.card - q : ℕ) + 2 * A.card := by
    exact_mod_cast h.outside
  have size : q + m ≤ A.card := h.size
  rw [Nat.cast_sub (show q ≤ A.card by omega)] at out
  have touch : (q : ℝ) * (common3 F a b c).card ≤ holes F A (common3 F a b c) := by
    exact_mod_cast h.touch_lower t crit nar le
  rw [extraCost_eq,internalArcs]
  unfold A at out touch
  linarith only [out,touch,shore_extended F a b c,
    Nat.cast_nonneg (α := ℝ) (shore F a b c).card]

end Erdos917
