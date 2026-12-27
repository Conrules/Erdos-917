import Erdos917.PricedRectangle

/-!
# Edges from a shore to a single-anchor class

Every such edge lies in a retained triangle with the visible anchor.
The two payments draw on different parts of the same account.
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {a b c j x y z : V}
    {B : Finset V}

noncomputable def singleView (F : SimpleGraph V) (a b c : V) :=
  (absent F b ∩ absent F c) \ missesThree F a b c

theorem mem_singleView {p : V} : p ∈ singleView F a b c ↔
    F.Adj a p ∧ ¬F.Adj b p ∧ ¬F.Adj c p := by
  simp only [singleView,mem_sdiff,mem_inter,mem_absent,mem_missesThree]
  tauto

theorem singleView_count (F : SimpleGraph V) (a b c : V) :
    ((singleView F a b c).card : ℝ) =
      (overlap F b c + 5 : ℝ) - ((missesThree F a b c).card+5 : ℝ) := by
  have sub : missesThree F a b c ⊆ absent F b ∩ absent F c := by
    simp only [Finset.subset_iff,mem_missesThree,mem_inter,mem_absent]
    tauto
  rw [singleView,card_sdiff_of_subset sub,Nat.cast_sub (card_le_card sub)]
  unfold overlap
  ring

theorem single_price (h : GreedyTriangle F x y z) (crit : EdgeCritical G 5)
    (scr : Screened G F) (low : totalCost F 4 < 0.3949*(Fintype.card V : ℝ)^2)
    (ch : Chargeable F x y z a (shore F a b c)) (sub : B ⊆ exterior F a b c)
    (see : ∀ p ∈ B, F.Adj j p) (adj : j = b ∨ j = c)
    {k l : ℝ} (hk : 0 ≤ k) (hl : 0 ≤ l) :
    let X := ((shore F a b c).card : ℝ)
    let Y := (B.card : ℝ)
    let t := cost F 4 x + 0.711*(Fintype.card V+2) - 2*cost F 4 a - cost F 4 j
    0 ≤ 4*k*l*((holes F (shore F a b c) B : ℝ) +
        k*extraCost F (shore F a b c) (cost F 4 a) + l*exteriorFree F x y z - X*Y) +
      (k*X+l*Y-k*l*t)^2 := by
  intro X Y t
  let f := fun p => cost F 4 p - cost F 4 a
  let g := residualCost F x y z
  have left (p) (hp : p ∈ shore F a b c) : 0 ≤ f p := sub_nonneg.mpr (ch.inside p hp)
  have bill (p) (hp : p ∈ shore F a b c) (v) (hv : v ∈ B) (pv : F.Adj p v) :
      t ≤ f p + g v := by
    obtain ⟨_,_,bp,cp⟩ := (mem_shore F).mp hp
    have jp : F.Adj j p := adj.elim (fun e => e.symm ▸ bp) (fun e => e.symm ▸ cp)
    have tri : AnchorTriple F j p v := ⟨jp,see v hv,pv⟩
    have bound := tri.cost_gap crit scr low h.first
    have out := (ch.external v ((mem_absent F).mp (mem_sdiff.mp (sub hv)).1)
      (mem_sdiff.mp (sub hv)).2).2
    unfold t f g
    linarith only [bound,out]
  have pay := holes_edge_price F (shore F a b c) B f g t left
    (fun p _ => h.residual_nonneg p) bill
  have sep : Disjoint (fourParts F x y z) B := by
    apply Finset.disjoint_left.mpr
    intro p hp he
    exact (ch.external p ((mem_absent F).mp (mem_sdiff.mp (sub he)).1)
      (mem_sdiff.mp (sub he)).2).1 hp
  have lim : ∑ p ∈ B, g p ≤ exteriorFree F x y z := by
    unfold g
    linarith only [h.exterior sep,h.first z]
  apply priced_rectangle (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (sum_nonneg left) h.exterior_nonneg hk hl (Nat.cast_nonneg _)
  exact pay.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left lim (Nat.cast_nonneg _)))

end Erdos917