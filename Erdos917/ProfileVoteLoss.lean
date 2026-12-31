import Erdos917.ProfileHighVotes
import Erdos917.ProfileSelective

/-!
# Counting the loss from exceptional colors at a single target
-/

namespace Erdos917.Profile
open Finset
open scoped Classical

open SimpleGraph Region

variable {V : Type*} {G : SimpleGraph V}
  {A B C O U W R L P Q X Y X₀ Y₀ : Finset V} {u v x y z p a b : V}
  {r k h s n d α μ : ℕ} {q θ β δ E τ η : ℝ}
  {w : V} {F : V → V → V → Fin 5} {f : V → Fin 5}
  {Ω : ℝ} {κ ν : ℕ}
  {D H X₁ Y₁ : Finset V} {i j : Fin 5} {M m l t g : ℝ}
  {T : Finset (V × V)} {K : Finset V} {ω : V × V → ℝ} {ϕ : V → ℝ}

/-- On the unremoved set, neighbors of the row that can see a point
of color 1 either deviate from the pair or appear in the reversal count. -/
theorem Anchors.loss_cover (e : Anchors G A X Y r)
    (ax : x ∈ A) (xy : y ∈ X) (c : Dye G x y r (F x y))
    (sub : D ⊆ X ∪ U) (K : Finset V) (hp : F x y p = 1) :
    hits G (D \ K) p ⊆ ((D \ K) \ hits G (D \ K) x) ∪
      (offPair G (D \ K) x (F x y) 1 2 ∪ reversedSet G F (U \ K) (x,y)) := by
  intro v vm
  obtain ⟨vd,vp⟩ := hits_iff.mp vm
  by_cases vx : G.Adj v x
  · refine mem_union_right _ ?_
    by_cases rev : F x y v = 2
    · obtain ⟨dm,nk⟩ := mem_sdiff.mp vd
      have vu := (mem_union.mp (sub dm)).resolve_left fun m => (e.first ax xy c).1 v m rev
      exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨vu,nk⟩,vx,rev⟩)
    · refine mem_union_left _ (mem_filter.mpr ⟨vd,vx,?_⟩)
      simp only [mem_insert,mem_singleton,not_or]
      exact ⟨fun h => c.diff vp (by rw [h]; decide) (h.trans hp.symm),rev⟩
  · exact mem_union_left _ (mem_sdiff.mpr ⟨vd,fun h => vx (hits_iff.mp h).2⟩)

theorem Anchors.loss_degree (e : Anchors G A X Y r)
    (ax : x ∈ A) (xy : y ∈ X) (c : Dye G x y r (F x y))
    (sub : D ⊆ X ∪ U) (K : Finset V) (hp : F x y p = 1) :
    (near G (D \ K) p).card + (near G (D \ K) x).card ≤
      (D \ K).card + (r+(reversedSet G F (U \ K) (x,y)).card) := by
  have a := (card_le_card (e.loss_cover ax xy c sub K hp)).trans
    ((card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _))
  rw [card_sdiff_of_subset hits_sub] at a
  have rare := c.left.rare (D \ K)
  rw [← offPair_card] at rare
  rw [near_hits,near_hits]
  have n : (hits G (D \ K) x).card ≤ (D \ K).card := card_le_card hits_sub
  exact le_trans (Nat.add_le_add_right (a.trans (Nat.add_le_add_left
    (Nat.add_le_add_right rare _) _)) _) (by rw [add_right_comm,Nat.sub_add_cancel n])

/-- A point in the opposite part cannot serve as the blocker when the
number of missing or reversed neighbors stays within the allowance. -/
theorem Ballots.internal (b : Ballots G A W R r F T ω δ)
    (e : Anchors G A X Y r) (s : Parts G A B C O q β r)
    (sub : W ⊆ X) (wr : W ⊆ R) (cr : C ⊆ R)
    (small : ∀ z ∈ W, (A.card:ℝ)-(hits G A z).card ≤ l)
    (c : FrequencyCut U K (frequency G F T ω) (l+2*δ))
    (bd : B ⊆ D) (pc : p ∈ C) (zw : z ∈ hits G W p) :
    (A.card:ℝ)*q + r < (near G (D \ K) p).card := by
  rw [near_hits]
  have low := s.flip.deg_B pc
  have restore := b.restore e sub wr small c (cr pc) zw D
  have mono : ((hits G B p).card:ℝ) ≤ (hits G D p).card :=
    Nat.cast_le.mpr (card_le_card (hits_mono bd))
  linarith only [low,restore,mono]

end Erdos917.Profile
