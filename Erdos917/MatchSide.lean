import Erdos917.SplitBudget

/-!
# Pair charges for all three shores in a single account
-/

namespace Erdos917.Accounts
open SimpleGraph Finset
open scoped Classical

structure MatchSide (s : Side) (l : Loss) (n S other : ℝ) : Prop where
  limit : l.J ≤ 2*s.m*(s.y-s.m)
  tangent : ∀ t r : ℝ, 0 ≤ t → 0 ≤ r →
    0 ≤ 4*r*(s.m^2 + t*(s.D-s.m*(2*n-S-s.c-other))-l.J) +
      (r*s.m+2*(s.y-s.m)-t*(other-(2*n+4*s.o)/7))^2

structure MatchSet (t : Data) (x y z : Loss) : Prop where
  a : MatchSide t.a x t.n t.sum t.b.c
  b : MatchSide t.b y t.n t.sum t.a.c
  d : MatchSide t.d z t.n t.sum t.a.c

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {a b c j : V}
    {m i q : ℕ} {S : ℝ}

theorem match_side (p : AnchorTriple F a b c) (crit : EdgeCritical G 5)
    (pair : Coupled G F) (le : F ≤ G) (s : ShoreData G F a (shore F a b c) m i q)
    (minimum : ∀ z ∈ shore F a b c, cost F 4 a ≤ cost F 4 z)
    (adj : j = b ∨ j = c) (total : S = cost F 4 a+cost F 4 b+cost F 4 c) :
    MatchSide (side F a b c m i q) (losses G F a b c m q)
      (Fintype.card V+2 : ℝ) S (cost F 4 j) := by
  constructor
  · simp only [losses,side,shoreArcs]
    split
    · next big =>
        obtain ⟨I,hi,size⟩ := s.exactCover big
        obtain ⟨_,col⟩ := (shore_anchors p.ab p.ac p.bc).binary crit le pair.narrow
        obtain ⟨_,mat⟩ := hi.matching col
        have bd := mat.arc_cap le col
        have len : ((shore F a b c \ I).card : ℝ) + I.card = (shore F a b c).card := by
          exact_mod_cast card_sdiff_add_card_eq_card hi.sub
        rw [size] at bd len
        rwa [← len,add_sub_cancel_left]
    have sz : (m : ℝ) ≤ (shore F a b c).card := by
      exact_mod_cast (Nat.le_add_left m q).trans s.size
    exact mul_nonneg (by positivity) (sub_nonneg.mpr sz)
  intro t r ht hr
  rcases adj with eq | eq
  · rw [eq,total]
    exact s.pair_price p crit pair le minimum ht hr
  rw [eq]
  have rev : AnchorTriple F a c b := ⟨p.ac,p.ab,p.bc.symm⟩
  have bill : S = cost F 4 a+cost F 4 c+cost F 4 b := by rw [total]; ring
  simp only [side,losses,bill]
  rw [shore_swap F a b c] at s minimum ⊢
  rw [overlap_symm F b c]
  exact s.pair_price rev crit pair le minimum ht hr

theorem match_set (h : GreedyTriangle F a b c) (crit : EdgeCritical G 5)
    (pair : Coupled G F) (le : F ≤ G)
    {m₁ b₁ q₁ m₂ b₂ q₂ m₃ b₃ q₃ : ℕ}
    (u₁ : ShoreData G F a (shore F a b c) m₁ b₁ q₁)
    (u₂ : ShoreData G F b (shore F b c a) m₂ b₂ q₂)
    (u₃ : ShoreData G F c (shore F c a b) m₃ b₃ q₃) :
    MatchSet (graphData F a b c m₁ b₁ q₁ m₂ b₂ q₂ m₃ b₃ q₃)
      (losses G F a b c m₁ q₁) (losses G F b c a m₂ q₂) (losses G F c a b m₃ q₃) := by
  have p := h.toAnchorTriple
  constructor
  · exact match_side p crit pair le u₁ h.chargeA.inside (Or.inl rfl) rfl
  · exact match_side p.rotate crit pair le u₂ h.chargeB.inside (j := a) (Or.inr rfl)
      (S := cost F 4 a+cost F 4 b+cost F 4 c) (by ring)
  exact match_side p.rotate.rotate crit pair le u₃ h.chargeD.inside (j := a) (Or.inl rfl)
    (S := cost F 4 a+cost F 4 b+cost F 4 c) (by ring)

end Erdos917.Accounts
