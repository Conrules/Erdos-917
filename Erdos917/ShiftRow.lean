import Erdos917.ShiftScalar

/-!
# Retesting a rectangle with one of its outside neighbors as anchor

Use only the neighbors of the new anchor in either of the two
original sets. The cover on the first set has a marked-edge cost.
-/

namespace Erdos917
open Finset SimpleGraph
open scoped Classical

variable {V : Type*} [Fintype V] {F G : SimpleGraph V} {W B D : Finset V}
    {a b z : V} {m i q : ℕ}

theorem shift_row (crit : EdgeCritical G 5) (pair : Coupled G F) (le : F ≤ G)
    (ab : F.Adj a b) (az : F.Adj a z) (bz : F.Adj b z)
    (left : ∀ x ∈ W, x ≠ a ∧ ¬F.Adj a x ∧ F.Adj b x)
    (right : ∀ x ∈ B, x ≠ b ∧ ¬F.Adj b x ∧ F.Adj a x)
    (floor : ∀ x ∈ W, cost F 4 a ≤ cost F 4 x)
    (s : ShoreData G F b B m i q) :
    ∃ r : ℝ, 0 ≤ r ∧ 2*r ≤ W.card ∧
      r*(2*(Fintype.card V+2)-2*cost F 4 a-2*cost F 4 b-cost F 4 z) ≤
        extraCost F W (cost F 4 a) ∧
      ∃ x y : ℝ, 0 ≤ x ∧ 0 ≤ y ∧
        2*(W.card : ℝ)-cost F 4 a-2*lackIn F W z-r ≤ x ∧
        2*(B.card : ℝ)-cost F 4 b-m-2*lackIn F B z ≤ y ∧
        x*y ≤ holes F W B := by
  let P := W.filter (F.Adj z)
  let Q := B.filter (F.Adj z)
  have sub : P ⊆ W := filter_subset _ _
  have sub' : Q ⊆ B := filter_subset _ _
  have first : P ⊆ shore F a b z := by
    intro x hx
    obtain ⟨ne,miss,bx⟩ := left x (sub hx)
    exact (mem_shore F).mpr ⟨ne,miss,bx,(mem_filter.mp hx).2⟩
  have second : Q ⊆ shore F b a z := by
    intro x hx
    obtain ⟨ne,miss,ax⟩ := right x (sub' hx)
    exact (mem_shore F).mpr ⟨ne,miss,ax,(mem_filter.mp hx).2⟩
  have frame := (shore_anchors ab az bz).subsets le_rfl first second
  obtain ⟨I,stable⟩ := maxStable_exists G P
  obtain ⟨x,y,hx,hy,lp,lq,bound⟩ := shifted_cover_product frame crit le pair.narrow
    (fun x h => (left x (sub h)).2.1) (fun x h => (right x (sub' h)).2.1) stable sub' s
  obtain ⟨_,binary⟩ := frame.binary crit le pair.narrow
  obtain ⟨f,mat⟩ := stable.matching binary
  refine ⟨(P \ I).card,Nat.cast_nonneg _,?_,?_,x,y,hx,hy,?_,?_,
    bound.trans (Nat.cast_le.mpr (holes_mono le_rfl sub sub'))⟩
  · have eq : ((P \ I).card : ℝ)+I.card = P.card := by
      exact_mod_cast card_sdiff_add_card_eq_card stable.sub
    linarith only [eq,mat.unmatched_card,Nat.cast_nonneg (α := ℝ) (I \ (P \ I).image f).card,
      show (P.card : ℝ) ≤ W.card from Nat.cast_le.mpr (card_le_card sub)]
  · have part : extraCost F P (cost F 4 a) ≤ extraCost F W (cost F 4 a) :=
      sum_le_sum_of_subset_of_nonneg sub fun x hx _ => sub_nonneg.mpr (floor x hx)
    apply le_trans _ part
    apply mat.extra le_rfl (fun x h => floor x (sub h))
    intro x ux y uy xy
    have bx := (left x (sub ux)).2.2
    have by' := (left y (sub uy)).2.2
    linarith only [marked_cost crit pair le bz bx (mem_filter.mp ux).2 by' (mem_filter.mp uy).2 xy]
  · have eq : (P.card : ℝ)+lackIn F W z = W.card := by
      exact_mod_cast card_filter_add_card_filter_not (s := W) (F.Adj z)
    linarith only [lp,eq]
  have eq : (Q.card : ℝ)+lackIn F B z = B.card := by
    exact_mod_cast card_filter_add_card_filter_not (s := B) (F.Adj z)
  linarith only [lq,eq]

end Erdos917