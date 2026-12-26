import Erdos917.RealAccounts

/-!
# The scalar inputs supplied by a pair of shores

Both the missing-pair count and the chosen side parameters are
independent of the order of the two opposite anchors.
-/

namespace Erdos917.Accounts
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {a b c : V}

noncomputable def side (F : SimpleGraph V) (a b c : V) (m i q : ℕ) : Side where
  c := cost F 4 a
  y := (shore F a b c).card
  o := (overlap F b c : ℝ) + 5
  m := m
  b := i
  q := q
  D := extraCost F (shore F a b c) (cost F 4 a)

noncomputable def between (F : SimpleGraph V) (a b c : V) : ℝ :=
  holes F (shore F a b c) (shore F b a c)

theorem between_flip (F : SimpleGraph V) (a b c : V) : between F a b c = between F b a c := by
  unfold between
  rw [holes_reverse]

theorem side_swap (F : SimpleGraph V) (a b c : V) (m i q : ℕ) :
    side F a b c m i q = side F a c b m i q := by
  unfold side
  rw [shore_swap F a b c,overlap_symm F b c]

theorem common_flip (F : SimpleGraph V) (a b c : V) : common3 F a b c = common3 F b a c := by
  ext p
  simp only [mem_common3]
  tauto

theorem miss_flip (F : SimpleGraph V) (a b c : V) :
    missesThree F a b c = missesThree F b a c := by
  ext p
  simp only [mem_missesThree]
  tauto

theorem miss_rotate (F : SimpleGraph V) (a b c : V) :
    missesThree F b c a = missesThree F a b c := by
  ext p
  simp only [mem_missesThree]
  tauto

theorem cross_side (t : AnchorTriple F a b c) (crit : EdgeCritical G 5)
    (nar : Narrow G F) (le : F ≤ G) {m i q l j r : ℕ}
    (p : ShoreData G F a (shore F a b c) m i q)
    (w : ShoreData G F b (shore F b a c) l j r) :
    Cross (side F a b c m i q) (side F b a c l j r)
      (Fintype.card V+2 : ℝ) (between F a b c) := by
  have left := p.pair_cost w (shore_anchors t.ab t.ac t.bc) crit nar le
    (fun _ h => ((mem_shore F).mp h).2.1) (fun _ h => ((mem_shore F).mp h).2.1)
  refine ⟨Nat.cast_nonneg _,?_,left.1,left.2⟩
  have raw : holes F (shore F a b c) (shore F b a c) ≤
      (Fintype.card V+2) * (Fintype.card V+2) := by
    rw [holes_card]
    refine (card_le_card (filter_subset _ _)).trans ?_
    rw [card_product]
    exact Nat.mul_le_mul ((card_le_univ _).trans (by omega)) ((card_le_univ _).trans (by omega))
  unfold between
  exact_mod_cast raw

theorem good_side (t : AnchorTriple F a b c) (crit : EdgeCritical G 5)
    (pair : Coupled G F) (le : F ≤ G) {m i q : ℕ}
    (p : ShoreData G F a (shore F a b c) m i q)
    (minimum : ∀ z ∈ shore F a b c, cost F 4 a ≤ cost F 4 z) :
    Good (side F a b c m i q) (Fintype.card V+2 : ℝ) (cost F 4 a+cost F 4 b+cost F 4 c)
      (common3 F a b c).card ((missesThree F a b c).card+5 : ℝ)
      (between F a b c) (between F c a b) := by
  have pos : 0 < cost F 4 a := cost_pos F (by norm_num) a
  have non : 0 ≤ extraCost F (shore F a b c) (cost F 4 a) :=
    sum_nonneg fun z hz => sub_nonneg.mpr (minimum z hz)
  refine ⟨?_,?_,pos,Nat.cast_nonneg _,Nat.cast_le.mpr p.cover,Nat.cast_le.mpr p.rank,
    ?_,?_,non,?_⟩
  · simp only [side]
    linarith only [t.shore_size]
  · exact add_le_add (Nat.cast_le.mpr (triple_le_pair F a b c)) le_rfl
  · simp only [side]
    exact_mod_cast p.size
  · simp only [side,cost]
    exact_mod_cast p.lower
  intro r s pr rs test
  apply payment pos non (J := internalArcs F (shore F a b c)) _ _ pr rs test
  · simp only [Side.demand,side,between]
    rw [holes_reverse F (shore F c a b),shore_swap F a c b]
    exact p.estimate t crit pair.narrow le
  intro h
  exact t.shifted_payment crit pair le minimum h le_rfl

theorem cyclic_cross (t : AnchorTriple F a b c) (crit : EdgeCritical G 5)
    (nar : Narrow G F) (le : F ≤ G) {m i q l j r : ℕ}
    (p : ShoreData G F a (shore F a b c) m i q)
    (w : ShoreData G F b (shore F b c a) l j r) :
    Cross (side F a b c m i q) (side F b c a l j r)
      (Fintype.card V+2 : ℝ) (between F a b c) := by
  rw [side_swap F b c a]
  rw [shore_swap F b c a] at w
  exact cross_side t crit nar le p w

end Erdos917.Accounts
