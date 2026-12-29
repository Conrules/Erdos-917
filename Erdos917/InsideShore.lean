import Erdos917.InsideArcs

/-!
# Neighbor-union constraints on shores of arbitrary size
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

open Accounts

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {a b c : V} {A : Finset V}
    {m i q : ℕ} {P r t u h d k : ℝ} {e : V → ℝ}


theorem ShoreData.positive_matching (s : ShoreData G F a A m i q) (pos : 0 < m)
    {g : V → Fin 5} (col : BinaryOn G A g) :
    ∃ I f, CoverMatch G A I f ∧ (A \ I).card = m := by
  by_cases big : 3 ≤ A.card
  · obtain ⟨I,hi,size⟩ := s.exactCover big
    obtain ⟨f,mat⟩ := hi.matching col
    exact ⟨I,f,mat,size⟩
  obtain ⟨I,hi,le,_⟩ := s.reports
  obtain ⟨f,mat⟩ := hi.matching col
  have fit := mat.fits
  have count := card_sdiff_add_card_eq_card hi.sub
  exact ⟨I,f,mat,by omega⟩

omit [Fintype V] in
theorem small_internal_le (F : SimpleGraph V) (A : Finset V) (small : A.card ≤ 2) :
    internalArcs F A ≤ 4 := by
  have unit (x : V) (_ : x ∈ A) : ((A.filter (F.Adj x)).card : ℝ) ≤ 2 := by
    exact_mod_cast (card_filter_le A (F.Adj x)).trans small
  have total := sum_le_sum unit
  rw [internal_degree_sum,sum_const,nsmul_eq_mul] at total
  have num : (A.card : ℝ) ≤ 2 := by exact_mod_cast small
  linarith only [total,num]

theorem ShoreData.inside_all (s : ShoreData G F a (shore F a b c) m i q)
    (p : AnchorTriple F a b c) (crit : EdgeCritical G 5)
    (pair : Coupled G F) (le : F ≤ G)
    (minimum : ∀ x ∈ shore F a b c, cost F 4 a ≤ cost F 4 x)
    (cap : CenterLimit G F P)
    (price : u ≤ 0.2*(Fintype.card V + 2 : ℝ)+P+
      (shore F a b c).card-2*cost F 4 a-pairPrice F a b c) :
    let A := shore F a b c
    m*u ≤ extraCost F A (cost F 4 a)-m*pairPrice F a b c + shoreArcs F A := by
  intro A
  rcases Nat.eq_zero_or_pos m with zero|pos
  · rw [zero,Nat.cast_zero,zero_mul,zero_mul,sub_zero]
    have nn : 0 ≤ extraCost F A (cost F 4 a) := sum_nonneg fun _ hx => sub_nonneg.mpr (minimum _ hx)
    unfold shoreArcs
    split
    · apply add_nonneg nn
      rw [← internal_degree_sum]
      exact sum_nonneg fun _ _ => Nat.cast_nonneg _
    simpa using nn
  obtain ⟨_,col⟩ := (shore_anchors p.ab p.ac p.bc).binary crit le pair.narrow
  obtain ⟨I,f,mat,size⟩ := s.positive_matching pos col
  have raw := (p.pair_weights crit pair le minimum).inside_all mat cap
    (c := cost F 4 a) (fun _ _ => le_rfl) price
  rw [size] at raw
  have one : (1 : ℝ) ≤ m := by exact_mod_cast pos
  unfold shoreArcs extraCost A
  split
  · linarith only [raw,one]
  next small =>
    linarith only [raw,one,small_internal_le F (shore F a b c) (by omega)]

end Erdos917
