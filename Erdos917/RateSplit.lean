import Erdos917.SplitBudget
import Erdos917.TriangleRate

/-!
# Rectangles with a variable triangle price
-/

namespace Erdos917.Accounts
open SimpleGraph Finset
open scoped Classical

variable {τ : ℕ}

structure RateSplitSide (τ : ℕ) (s : Side) (r : Loss) (n S a u p q H Y center : ℝ) : Prop where
  whole : RectangleBound (s.available r u p q) s.y Y s.D H
    (a+(τ : ℝ)/1000 * n-2*s.c-center)
  rest : RectangleBound (s.available r u p q) (s.y-2*s.m) Y
    (s.D-s.m*(2*n-S-s.c-center)) H (a+(τ : ℝ)/1000 * n-2*s.c-center)

structure RateSplitPrice (τ : ℕ) (t : Data) (x y : Loss) (w L R : ℝ) : Prop where
  left : RateSplitSide τ t.a x t.n t.sum t.a.c t.u t.ab t.da L (t.b.o-t.z) t.b.c
  right : RateSplitSide τ t.b y t.n t.sum t.a.c t.u t.bd t.ab R (t.a.o-t.z) t.a.c
  nonLeft : 0 ≤ L
  nonRight : 0 ≤ R
  combined : L+R ≤ t.left-w

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {a b c j x y z : V}
    {B : Finset V} {m i q : ℕ} {S : ℝ}

theorem rate_split_side (h : GreedyTriangle F x y z) (t : AnchorTriple F a b c)
    (crit : EdgeCritical G 5) (scr : Screened G F)
    (rate : TriangleRate F τ)
    (s : ShoreData G F a (shore F a b c) m i q) (ch : Chargeable F x y z a (shore F a b c))
    (sub : B ⊆ exterior F a b c) (see : ∀ p ∈ B, F.Adj j p) (adj : j = b ∨ j = c)
    (tot : S = cost F 4 a + cost F 4 b + cost F 4 c) :
    RateSplitSide τ (side F a b c m i q) (losses G F a b c m q) (Fintype.card V+2)
      S (cost F 4 x) (common3 F a b c).card (between F a b c) (between F c a b)
      (∑ p ∈ B, residualCost F x y z p) B.card (cost F 4 j) := by
  have use (A : Finset V) (inc : A ⊆ shore F a b c) (D : ℝ)
      (bound : extraCost F A (cost F 4 a) ≤ D) :
      RectangleBound ((side F a b c m i q).available (losses G F a b c m q)
        (common3 F a b c).card (between F a b c) (between F c a b))
        A.card B.card D (∑ p ∈ B, residualCost F x y z p)
        (cost F 4 x + (τ : ℝ)/1000 * (Fintype.card V+2) - 2*cost F 4 a - cost F 4 j) := by
    intro k l hk hl
    have price := rate.rectangle h ch sub see adj inc bound hk hl
    dsimp only at price
    have less := s.available scr.le inc sub
    exact price.trans (add_le_add (mul_le_mul_of_nonneg_left
      (sub_le_sub (add_le_add (add_le_add less le_rfl) le_rfl) le_rfl) (by positivity)) le_rfl)
  refine ⟨use _ (Subset.refl _) _ le_rfl,?_⟩
  let w := 2*(Fintype.card V+2 : ℝ)-S-cost F 4 a-cost F 4 j
  have costEq : w = pairPrice F a b c ∨ w = pairPrice F a c b := by
    rcases adj with rfl | rfl
    · left
      simp only [w,tot,pairPrice]
    right
    simp only [w,tot,pairPrice]
    ring
  obtain ⟨A,inc,sz,pay⟩ := s.rest_price t crit scr.toCoupled scr.le ch.inside costEq
  have est := use A inc _ pay
  rw [sz] at est
  exact est

theorem rate_split_of_shores (h : GreedyTriangle F a b c) (crit : EdgeCritical G 5)
    (scr : Screened G F) (rate : TriangleRate F τ)
    {m₁ b₁ q₁ m₂ b₂ q₂ m₃ b₃ q₃ : ℕ}
    (u₁ : ShoreData G F a (shore F a b c) m₁ b₁ q₁)
    (u₂ : ShoreData G F b (shore F b c a) m₂ b₂ q₂) :
    RateSplitPrice τ (graphData F a b c m₁ b₁ q₁ m₂ b₂ q₂ m₃ b₃ q₃)
      (losses G F a b c m₁ q₁) (losses G F b c a m₂ q₂)
      (extraCost F (common3 F a b c) (cost F 4 c))
      (singlesBill F a b c (singleView F b c a)) (singlesBill F a b c (singleView F a b c)) := by
  have first : singleView F b c a ⊆ exterior F a b c := by
    intro v hv
    obtain ⟨_,neg,miss⟩ := mem_singleView.mp hv
    exact mem_sdiff.mpr ⟨(mem_absent F).mpr miss,fun m => neg ((mem_shore F).mp m).2.2.2⟩
  have second : singleView F a b c ⊆ exterior F b c a := by
    intro v hv
    obtain ⟨_,miss,neg⟩ := mem_singleView.mp hv
    exact mem_sdiff.mpr ⟨(mem_absent F).mpr miss,fun m => neg ((mem_shore F).mp m).2.2.1⟩
  refine ⟨?_,?_,sum_nonneg fun p _ => h.residual_nonneg p,
    sum_nonneg fun p _ => h.residual_nonneg p,?_⟩
  · have price := rate_split_side h h.toAnchorTriple crit scr rate u₁ h.chargeA first
      (fun _ hv => (mem_singleView.mp hv).1) (Or.inl rfl) rfl
    rw [singleView_count,miss_rotate F a b c] at price
    exact price
  · have price := rate_split_side h h.toAnchorTriple.rotate crit scr rate u₂ h.chargeB second
      (fun _ hv => (mem_singleView.mp hv).1) (Or.inr rfl)
      (S := cost F 4 a+cost F 4 b+cost F 4 c) (by ring)
    rw [singleView_count,common3_rotate F a b c] at price
    exact price
  rw [data_left,add_sub_cancel_right]
  exact h.singles_bound

end Erdos917.Accounts