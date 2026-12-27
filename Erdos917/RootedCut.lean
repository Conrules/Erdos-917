import Erdos917.RootedCubic
import Erdos917.GroupRest

/-!
# Accounting for a cut with an allowance on the complementary degrees

The allowance is on a sum. The root need not maximize the degree.
-/

namespace Erdos917.Rooted
open Finset SimpleGraph EdgeRows
open scoped Classical

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {H B : Finset V} {t : ℝ}

theorem arcs_full (F : SimpleGraph V) :
    internalArcs F univ = (arcs F).card := by
  rw [← internal_degree_sum,arcs_count,Nat.cast_sum]
  rfl

omit [Fintype V] in
theorem arcs_nonnegative (F : SimpleGraph V) (H : Finset V) :
    0 ≤ internalArcs F H := by
  rw [← internal_degree_sum]
  exact sum_nonneg fun _ _ => Nat.cast_nonneg _

omit [Fintype V] in
theorem arcs_mono (le : F ≤ G) (H : Finset V) :
    internalArcs F H ≤ internalArcs G H := by
  unfold internalArcs
  exact sub_le_sub_left (Nat.cast_le.mpr (holes_mono le (Subset.refl H) (Subset.refl H))) _

theorem parts_size (dis : Disjoint H B) (full : H ∪ B = univ) :
    (H.card : ℝ)+B.card = Fintype.card V := by
  rw [← Nat.cast_add,← card_union_of_disjoint dis,full,card_univ]

noncomputable def degreeSum (F : SimpleGraph V) (B : Finset V) : ℝ :=
  ∑ u ∈ B, ((outNbr F u).card : ℝ)

theorem degreeSum_le (cap : ∀ u ∈ B, (outNbr F u).card ≤ H.card + t) :
    degreeSum F B ≤ (H.card : ℝ)*B.card + t*B.card := by
  unfold degreeSum
  rw [← add_mul,mul_comm,← nsmul_eq_mul,← sum_const]
  exact sum_le_sum cap

theorem complement_charge (dis : Disjoint H B) (full : H ∪ B = univ)
    (avg : degreeSum F B ≤ (H.card : ℝ)*B.card+t) :
    internalArcs F B ≤ holes F H B + t := by
  have one (u : V) (_ : u ∈ B) :
      ((outNbr F u).card : ℝ)+lackIn F univ u = Fintype.card V := by
    exact_mod_cast out_lack F u
  have all := sum_congr (rfl : B = B) one
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,← parts_size dis full,← Nat.cast_sum,← Nat.cast_sum] at all
  unfold degreeSum at avg
  rw [← Nat.cast_sum] at avg
  have eq := holes_disjoint F B dis
  rw [full,holes_reverse F B H] at eq
  have cast : (holes F B univ : ℝ) = holes F H B+(holes F B B : ℝ) := by exact_mod_cast eq
  unfold internalArcs
  unfold holes at cast ⊢
  linarith only [all,avg,cast]

noncomputable def edits (F : SimpleGraph V) (H B : Finset V) : ℝ :=
  (internalArcs F H + internalArcs F B)/2 + holes F H B

omit [Fintype V] in
theorem edits_nonnegative (F : SimpleGraph V) (H B : Finset V) : 0 ≤ edits F H B :=
  add_nonneg (div_nonneg (add_nonneg (arcs_nonnegative F H) (arcs_nonnegative F B))
    (by norm_num)) (Nat.cast_nonneg _)

theorem cut_estimates (dis : Disjoint H B) (full : H ∪ B = univ)
    (avg : degreeSum F B ≤ (H.card : ℝ)*B.card+t) :
    ((arcs F).card : ℝ) ≤ 2*(H.card : ℝ)*B.card + internalArcs F H + t ∧
    edits F H B+3*((arcs F).card : ℝ)/2 ≤
      3*(H.card : ℝ)*B.card+2*(internalArcs F H+t) := by
  have eq := arcs_union F dis
  rw [full,arcs_full] at eq
  have le := complement_charge dis full avg
  unfold edits
  constructor
  · linarith only [eq,le,Nat.cast_nonneg (α := ℝ) (holes F H B)]
  linarith only [eq,le]

end Erdos917.Rooted
