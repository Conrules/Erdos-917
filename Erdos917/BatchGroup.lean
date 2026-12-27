import Erdos917.ExteriorBase

/-!
# Common nonneighbors throughout a larger set

Both endpoints of a private edge miss the first anchor. For any
subset W of that nonneighborhood, charge the ordered edges of W
once and allow all incidences from its complement.
-/

namespace Erdos917
open SimpleGraph Finset EdgeRows
open scoped Classical

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {x y a : V}
    {A W T X : Finset V} {p : V → V} {b : ℝ}

theorem lackIn_overlap (F : SimpleGraph V) (W : Finset V) (x y : V) :
    lackIn F W x + lackIn F W y ≤ W.card + overlap F x y := by
  let P := W.filter fun z => ¬F.Adj x z
  let Q := W.filter fun z => ¬F.Adj y z
  have sub : P ∪ Q ⊆ W := union_subset (filter_subset _ _) (filter_subset _ _)
  have common : P ∩ Q ⊆ absent F x ∩ absent F y := by
    intro z hz
    rw [mem_inter,mem_absent,mem_absent]
    exact ⟨(mem_filter.mp (mem_inter.mp hz).1).2,(mem_filter.mp (mem_inter.mp hz).2).2⟩
  exact (card_union_add_card_inter P Q).symm.le.trans
    (Nat.add_le_add (card_le_card sub) (card_le_card common))

theorem group_price (F : SimpleGraph V) (W : Finset V)
    (limit : ((link F x y).card : ℝ) + b ≤ 0.8 * Fintype.card V) :
    b + 0.2*(Fintype.card V+2) + (W.card : ℝ) ≤ cost F 4 x + cost F 4 y +
      ((W.card : ℝ) - lackIn F W x) + ((W.card : ℝ) - lackIn F W y) := by
  have eq : link F x y = outNbr F x ∩ outNbr F y := by ext z; simp
  have count : ((link F x y).card : ℝ) + lack F x + lack F y =
      Fintype.card V + (overlap F x y : ℝ) := by
    rw [eq]
    exact_mod_cast pair_count F x y
  have miss : (lackIn F W x : ℝ) + lackIn F W y ≤ (W.card : ℝ) + overlap F x y := by
    exact_mod_cast lackIn_overlap F W x y
  unfold cost
  linarith only [limit,count,miss]

theorem group_charges (F : SimpleGraph V) (sub : W ⊆ absent F a)
    {B : Finset V} (inside : B ⊆ absent F a) :
    (∑ x ∈ B, ((W.card : ℝ)-lackIn F W x)) + 4*W.card ≤ internalArcs F W +
      (cost F 4 a-W.card)*W.card := by
  have pay := sum_le_sum_of_subset_of_nonneg (f := fun x => ((W.card : ℝ)-lackIn F W x))
    inside (fun _ _ _ => sub_nonneg.mpr (Nat.cast_le.mpr (card_filter_le _ _)))
  have holes_le : (holes F W W : ℝ) ≤ holes F (absent F a) W :=
    Nat.cast_le.mpr (holes_mono le_rfl sub (Subset.refl W))
  apply (add_le_add_left pay (4*W.card)).trans
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,← Nat.cast_sum]
  change (lack F a : ℝ)*W.card - holes F (absent F a) W + 4*W.card ≤ _
  unfold internalArcs cost
  linarith only [holes_le,Nat.cast_nonneg (α := ℝ) W.card]

theorem PrivateBatch.group_total (w : PrivateBatch G F a A T X p)
    (large : W ⊆ absent F a) (sub : A ⊆ W)
    (limit : ∀ x y, G.Adj x y → ((link F x y).card : ℝ) + b ≤ 0.8 * Fintype.card V) :
    X.card * (b + 0.2*(Fintype.card V+2) + (W.card : ℝ)) + 4*W.card ≤
      (∑ z ∈ X, cost F 4 z) + (∑ z ∈ X.image p, cost F 4 z) +
        internalArcs F W + (cost F 4 a-W.card)*W.card := by
  have raw := sum_le_sum (s := X) fun x hx => group_price F W (limit _ _ (w.edge _ hx))
  rw [sum_const,nsmul_eq_mul,sum_add_distrib,sum_add_distrib,sum_add_distrib] at raw
  have xsub := w.sub.trans w.targets.sub
  have sep := w.sep.mono xsub (Subset.refl (X.image p))
  have part : X.image p ⊆ absent F a := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact (mem_absent F).mpr (w.miss _ hx)
  have total := group_charges F large (union_subset ((xsub.trans sub).trans large) part)
  rw [sum_union sep,sum_image w.inj] at total
  rw [sum_image w.inj]
  linarith only [raw,total]

end Erdos917