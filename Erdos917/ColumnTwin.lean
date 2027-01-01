import Erdos917.ColumnCrowded

/-!
# Simultaneous lower bounds for conflict centers after vertex deletion
-/

namespace Erdos917.ColumnElim
open Finset Module Submodule
open scoped Classical

open TraceFit Rooted Avoiding EdgeRows Crossing

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {X Y B : Finset V}
  {P Q : V → V → Prop} {r m k t : ℕ} {x y p q u : V}
  {L K E δ ε : ℝ}

open Variation

theorem Cluster.relax {K' E' : ℝ} (h : Cluster G X Y P Q u K E)
    (wk : K' ≤ K) (we : E ≤ E') : Cluster G X Y P Q u K' E' := by
  obtain ⟨yu,D,big,arc⟩ := h
  refine ⟨yu,D,?_,?_⟩
  · exact (mul_le_mul_of_nonneg_left wk (by positivity)).trans_lt
      (big.trans_le (mul_le_mul_of_nonneg_right we (Nat.cast_nonneg _)))
  intro x z e
  obtain ⟨a,b,c,d,f,g,h⟩ := arc x z e
  exact ⟨a,b,c,d,f,g,wk.trans (h.trans (mul_le_mul_of_nonneg_right we (Nat.cast_nonneg _)))⟩

theorem centers_mono {K' E' : ℝ} (G : SimpleGraph V) (X Y : Finset V)
    (P Q : V → V → Prop) (wk : K' ≤ K) (we : E ≤ E') :
    centers G X Y P Q K E ⊆ centers G X Y P Q K' E' := by
  intro u hu
  obtain ⟨a,b⟩ := mem_filter.mp hu
  exact mem_filter.mpr ⟨a,b.relax wk we⟩

structure Twin (G : SimpleGraph V) (X Y B : Finset V) (m : ℕ) (δ L K E : ℝ) : Prop where
  table : DenseBare G X Y (listed B) (listed B) B.card m m δ
  right : (Fintype.card V:ℝ) < L*(centers G X Y (listed B) (listed B) K E).card
  left : (Fintype.card V:ℝ) < L*(centers G Y X (listed B) (listed B) K E).card

theorem DenseBare.twin {K' : ℝ}
    (h : DenseBare G X Y (listed B) (listed B) B.card m m δ)
    (n : 0 < Fintype.card V) (hL : 1 ≤ L) (wide : 3 ≤ L*δ)
    (hk : 1 ≤ K) (width : (m:ℝ) ≤ K) (scale : (Fintype.card V:ℝ) ≤ K^2)
    (cap : stage L m K (Fintype.card V)*K ≤ (Fintype.card V:ℝ))
    (wk : K' ≤ K) (we : stage L m K (Fintype.card V) ≤ E) :
    Twin G X Y B m δ L K' E := by
  have a := h.centers_many n hL wide hk width scale cap
  have b := h.flip.centers_many n hL wide hk width scale cap
  have lp := zero_le_one.trans hL
  exact ⟨h,a.trans_le (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (card_le_card (centers_mono _ _ _ _ _ wk we))) lp),
    b.trans_le (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (card_le_card (centers_mono _ _ _ _ _ wk we))) lp)⟩

theorem forced_centers [DecidableRel F.Adj] {K' : ℝ} (crit : EdgeCritical G 5)
    (low : MatchingBound (without G B) m)
    (le : F ≤ G) (he : 0 < ε) (eq : δ = (ε/18)^3/6)
    (size : 1 < δ*Fintype.card V) (budget : (B.card:ℝ) ≤ δ*Fintype.card V)
    (kp : 0 < k) (big : 8 ≤ (k:ℝ)*δ)
    (add : 2*((k:ℝ)+2)*B.card + 30*m + 30*m ≤ δ/2*Fintype.card V)
    (hL : 1 ≤ L) (wide : 3 ≤ L*δ)
    (hk : 1 ≤ K) (width : 30*(m:ℝ) ≤ K) (scale : (Fintype.card V:ℝ) ≤ K^2)
    (cap : stage L (30*m) K (Fintype.card V)*K ≤ (Fintype.card V:ℝ))
    (wk : K' ≤ K) (we : stage L (30*m) K (Fintype.card V) ≤ E)
    (dense : (1/4+ε)*(Fintype.card V:ℝ)^2 ≤ F.edgeFinset.card) :
    ∃ U ⊆ univ \ B, ∃ W ⊆ univ \ B, Twin G U W B (30*m) δ L K' E := by
  have nz : 0 < Fintype.card V := by
    by_contra! zero
    norm_num [Nat.eq_zero_of_le_zero zero] at size
  obtain ⟨U,l,W,r,h⟩ := after_excess crit low le he eq size budget kp big add dense
  exact ⟨U,l,W,r,h.twin nz hL wide hk (by push_cast; exact width) scale
    (by push_cast; exact cap) wk (by push_cast; exact we)⟩

end Erdos917.ColumnElim
