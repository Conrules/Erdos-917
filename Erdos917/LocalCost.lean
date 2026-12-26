import Erdos917.Reciprocal

/-!
# Simultaneous control by two different missing degrees

On any chosen part of a common neighborhood one may use, point by
point, the better of the global missing degree plus two and twice
the local missing degree plus one. Both missing degrees can be
taken in the original graph.
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} {G F : SimpleGraph V} {A T : Finset V} {f : V → Fin 5} {x a b : V}

/-- Missing degree within a finite set, counting the vertex when present. -/
noncomputable def lackIn (G : SimpleGraph V) (T : Finset V) (x : V) : ℕ :=
  (T.filter (fun y => ¬G.Adj x y)).card

theorem lackIn_pos (G : SimpleGraph V) (hx : x ∈ T) : 0 < lackIn G T x :=
  card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,fun e => e.ne rfl⟩⟩

theorem BinaryOn.local_bound (b : BinaryOn G A f) (sub : A ⊆ T) (hx : x ∈ A) :
    A.card + (sameSide G A f x).card ≤
      2 * lackIn G T x + (otherSide G A f x).card := by
  have miss : A \ otherSide G A f x ⊆ T.filter (fun y => ¬G.Adj x y) := by
    intro y hy
    obtain ⟨mem,non⟩ := mem_sdiff.mp hy
    exact mem_filter.mpr ⟨sub mem,fun e => non (b.neighbor_other hx mem e)⟩
  have le : (A \ otherSide G A f x).card ≤ lackIn G T x := card_le_card miss
  rw [card_sdiff_of_subset (show otherSide G A f x ⊆ A from
    fun _ hy => (mem_component.mp (mem_filter.mp hy).1).1)] at le
  have total : (sameSide G A f x).card + (otherSide G A f x).card ≤ A.card :=
    (side_sizes G A f x).le.trans (card_le_card (filter_subset _ _))
  omega

variable [Fintype V]

/-- The unshifted cost for the bipartite erasures. -/
noncomputable def localCost (G : SimpleGraph V) (T : Finset V) (x : V) : ℕ :=
  min (lack G x + 1) (2 * lackIn G T x)

theorem TwoOff.local_reciprocal (h : TwoOff G a A) (crit : EdgeCritical G 5) (sub : A ⊆ T) :
    ∑ x ∈ A, 1 / ((localCost G T x : ℝ) + 1) ≤ 1 := by
  refine h.weighted (localCost G T) ?_ ?_
  · exact fun _ hx => lt_min (Nat.succ_pos _) (Nat.mul_pos (by decide) (lackIn_pos G (sub hx)))
  intro B hB g bin y hy
  have p := (h.mono (show (B : Set V) ⊆ A from hB)).side_bound crit bin hy
  have q := bin.local_bound (hB.trans sub) hy
  unfold localCost
  omega

private theorem independent_cost (ind : ∀ x ∈ A, ∀ y ∈ A, ¬G.Adj x y) (sub : A ⊆ T)
    (hx : x ∈ A) : A.card ≤ localCost G T x := by
  have p : A.card ≤ lack G x :=
    card_le_card fun _ hy => mem_filter.mpr ⟨mem_univ _,ind _ hx _ hy⟩
  have q : A.card ≤ lackIn G T x :=
    card_le_card fun _ hy => mem_filter.mpr ⟨sub hy,ind _ hx _ hy⟩
  unfold localCost
  omega

/-- All subsets of a common neighborhood satisfy a single bound, and
the set in which to count local nonneighbors is arbitrary. -/
theorem Narrow.local_reciprocal (h : Narrow G F) (crit : EdgeCritical G 5)
    (le : F ≤ G) (e : F.Adj a b) (inside : (A : Set V) ⊆ Erdos917.common F a b) (sub : A ⊆ T) :
    ∑ x ∈ A, 1 / ((localCost G T x : ℝ) + 1) ≤ 1 := by
  rcases h.common crit le e with ind | off
  · rcases A.eq_empty_or_nonempty with rfl | ne
    · simp
    have pos : 0 < (A.card : ℝ) := by exact_mod_cast card_pos.mpr ne
    calc
      _ ≤ ∑ _ ∈ A, 1 / (A.card : ℝ) := by
        apply sum_le_sum
        intro x hx
        have p : (A.card : ℝ) ≤ localCost G T x := Nat.cast_le.mpr
          (independent_cost (fun _ hu _ hv => ind _ (inside hu) _ (inside hv)) sub hx)
        exact one_div_le_one_div_of_le pos (by linarith)
      _ = 1 := by rw [sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one,div_self pos.ne']
  · exact (off.mono inside).local_reciprocal crit sub

/-- In particular we may use the missing degrees of the retained graph. -/
theorem Narrow.reciprocal (h : Narrow G F) (crit : EdgeCritical G 5)
    (le : F ≤ G) (e : F.Adj a b) (inside : (A : Set V) ⊆ Erdos917.common F a b) :
    ∑ x ∈ A, 1 / ((lack F x : ℝ) + 2) ≤ 1 := by
  refine le_trans (sum_le_sum ?_) (h.local_reciprocal crit le e inside (Subset.refl A))
  intro x _
  have c : localCost G A x ≤ lack F x + 1 :=
    (min_le_left _ _).trans (Nat.add_le_add_right (lack_antitone le x) 1)
  have c' : (localCost G A x : ℝ) ≤ (lack F x : ℝ) + 1 := by exact_mod_cast c
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

end Erdos917
