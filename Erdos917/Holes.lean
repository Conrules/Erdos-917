import Erdos917.Nullity
import Erdos917.Anchors
import Erdos917.LocalCost

/-!
# Two independent shores with opposite anchors

Each blocker is a nonneighbor of the opposite anchor outside
the shore. This yields a product inequality without an induced
matching bound. A spanning subgraph can be used on both sides.
-/

namespace Erdos917
open Finset SimpleGraph
open scoped Classical

variable {V : Type*} {F G : SimpleGraph V} {a b c : V} {U W A B : Finset V}

/-- Number of ordered nonedges from the first set to the second set. -/
noncomputable def holes (F : SimpleGraph V) (A B : Finset V) : ℕ :=
  ∑ x ∈ A, lackIn F B x

theorem holes_mono (le : F ≤ G) (left : U ⊆ A) (right : W ⊆ B) :
    holes G U W ≤ holes F A B := by
  unfold holes
  refine le_trans (sum_le_sum ?_) (sum_le_sum_of_subset left)
  intro x _
  exact card_le_card fun _ hy => mem_filter.mpr
    ⟨right (mem_filter.mp hy).1,fun e => (mem_filter.mp hy).2 (le e)⟩

theorem holes_full (no : ∀ x ∈ A, ∀ y ∈ B, ¬F.Adj x y) :
    holes F A B = A.card * B.card := by
  have eq (x) (hx : x ∈ A) : lackIn F B x = B.card :=
    congrArg Finset.card (filter_true_of_mem (no x hx))
  unfold holes
  rw [sum_congr rfl eq,sum_const,smul_eq_mul]

theorem holes_reverse (F : SimpleGraph V) (A B : Finset V) : holes F A B = holes F B A := by
  simp only [holes,lackIn,card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
  by_cases e : F.Adj x y
  · simp [e,e.symm]
  · simp [e,mt Adj.symm e]

theorem holes_across (G : SimpleGraph V) (U W : Finset V) :
    missing (across G U W) = holes G U W := by
  unfold missing
  rw [Fintype.card_subtype,card_filter,Fintype.sum_prod_type]
  unfold holes lackIn
  rw [← sum_attach U]
  refine sum_congr rfl fun x _ => ?_
  rw [card_filter,← sum_attach W]
  apply sum_congr rfl
  intro y _
  by_cases e : G.Adj x.val y.val <;> simp [across,e]

variable [Fintype V]

theorem blockers_outside (le : F ≤ G) (sub : ∀ x ∈ U, ¬F.Adj a x)
    (ind : ∀ x ∈ U, ∀ y ∈ U, ¬G.Adj x y) :
    Fintype.card (blockers G a U) + U.card ≤ lack F a := by
  let L := univ.filter (fun y => ¬F.Adj a y)
  have size : Fintype.card (blockers G a U) ≤ (L \ U).card := by
    rw [Fintype.card_subtype]
    apply card_le_card
    intro p hp
    obtain ⟨no,x,hx,e⟩ := (mem_filter.mp hp).2
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,fun ep => no (le ep)⟩,
      fun hu => ind x hx p hu e⟩
  have incl : U ⊆ L := fun _ hx => mem_filter.mpr ⟨mem_univ _,sub _ hx⟩
  rw [card_sdiff_of_subset incl] at size
  have small := card_le_card incl
  change _ ≤ L.card
  omega

/-- The positive parts of two independent-set excesses multiply. -/
theorem Anchors.holes (h : Anchors G a b c U W) (crit : EdgeCritical G 5) (le : F ≤ G)
    (hu : ∀ x ∈ U, ¬F.Adj a x) (hw : ∀ y ∈ W, ¬F.Adj b y)
    (iu : ∀ x ∈ U, ∀ y ∈ U, ¬G.Adj x y)
    (iw : ∀ x ∈ W, ∀ y ∈ W, ¬G.Adj x y) :
    (2 * U.card - lack F a) * (2 * W.card - lack F b) ≤ Erdos917.holes F U W := by
  have bound := witness_product (h.certified crit)
  have coe (S : Finset V) : Fintype.card (↑S : Set V) = S.card := by
    rw [Fintype.card_subtype]
    exact congrArg Finset.card (by ext; simp)
  rw [holes_across,coe U,coe W] at bound
  have p := blockers_outside le hu iu
  have q := blockers_outside le hw iw
  refine le_trans ?_ (bound.trans (holes_mono le (Subset.refl U) (Subset.refl W)))
  apply Nat.mul_le_mul <;> omega

end Erdos917
