import Erdos917.FanBound
import Erdos917.Triangle758

/-!
# Pricing an arbitrary part of a shore

An edge from a subset of the shore to an exterior class sees
the same third vertex. We charge the exact residual of the exterior
class and may later add the charges of disjoint classes.
-/

namespace Erdos917
open SimpleGraph Finset Accounts
open scoped Classical

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {a b c j x y z : V}
    {A B : Finset V} {m i q : ℕ} {D k l : ℝ}

theorem ShoreData.available (s : ShoreData G F a (shore F a b c) m i q)
    (le : F ≤ G) (inc : A ⊆ shore F a b c) (sub : B ⊆ exterior F a b c) :
    (holes F A B : ℝ) ≤ (side F a b c m i q).available
      (losses G F a b c m q) (common3 F a b c).card (between F a b c) (between F c a b) := by
  have pay := s.reach_estimate le (M := (holes F A B : ℝ)) (by
    have mono := holes_mono (F := F) le_rfl inc sub
    exact (Nat.cast_le.mpr mono).trans (le_add_of_nonneg_right (by positivity)))
  simp only [Side.available,Side.demand,Side.targets,side,losses,between]
  rw [holes_reverse F (shore F c a b),shore_swap F a c b]
  linarith only [pay]

theorem part_price (h : GreedyTriangle F x y z) (crit : EdgeCritical G 5)
    (scr : Screened G F) (low : totalCost F 4 < 0.3949*(Fintype.card V : ℝ)^2)
    (ch : Chargeable F x y z a (shore F a b c)) (sub : B ⊆ exterior F a b c)
    (see : ∀ p ∈ B, F.Adj j p) (adj : j = b ∨ j = c)
    (inc : A ⊆ shore F a b c) (bound : extraCost F A (cost F 4 a) ≤ D)
    (hk : 0 ≤ k) (hl : 0 ≤ l) :
    let X := (A.card : ℝ)
    let Y := (B.card : ℝ)
    let H := ∑ p ∈ B, residualCost F x y z p
    let t := cost F 4 x + 0.758*(Fintype.card V+2) - 2*cost F 4 a - cost F 4 j
    0 ≤ 4*k*l*((holes F A B : ℝ) + k*D + l*H-X*Y) + (k*X+l*Y-k*l*t)^2 := by
  intro X Y H t
  let f := fun p => cost F 4 p - cost F 4 a
  let g := residualCost F x y z
  have left (p) (hp : p ∈ A) : 0 ≤ f p := sub_nonneg.mpr (ch.inside p (inc hp))
  have bill (p) (hp : p ∈ A) (v) (hv : v ∈ B) (pv : F.Adj p v) :
      t ≤ f p + g v := by
    obtain ⟨_,_,bp,cp⟩ := (mem_shore F).mp (inc hp)
    have jp : F.Adj j p := adj.elim (fun e => e.symm ▸ bp) (fun e => e.symm ▸ cp)
    have tri : AnchorTriple F j p v := ⟨jp,see v hv,pv⟩
    have price := tri.cost_gap_758 crit scr low h.first
    have out := (ch.external v ((mem_absent F).mp (mem_sdiff.mp (sub hv)).1)
      (mem_sdiff.mp (sub hv)).2).2
    unfold t f g
    linarith only [price,out]
  have pay := holes_edge_price F A B f g t left (fun p _ => h.residual_nonneg p) bill
  apply priced_rectangle (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    ((sum_nonneg left).trans bound) (sum_nonneg fun p _ => h.residual_nonneg p)
    hk hl (Nat.cast_nonneg _)
  exact pay.trans (add_le_add (mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg _)) le_rfl)

end Erdos917
