import Erdos917.SingleView

/-!
# Two applications to the same greedy triangle

Each of the first two shores is paired with the vertices seeing
only the opposite anchor. The number of missing pairs is bounded
by the shore account after paying for the losses to the common set.
-/

namespace Erdos917.Accounts
open SimpleGraph Finset
open scoped Classical

noncomputable def Side.available (s : Side) (l : Loss) (u p q : ℝ) :=
  s.D + l.J - s.demand u p q + s.targets*(s.targets-s.m) - l.f

def FanSide (s : Side) (l : Loss) (n a u p q H Y center : ℝ) : Prop :=
  ∀ k h : ℝ, 0 ≤ k → 0 ≤ h →
    0 ≤ 4*k*h*(s.available l u p q+k*s.D+h*H-s.y*Y) +
      (k*s.y+h*Y-k*h*(a+0.711*n-2*s.c-center))^2

structure Fan (t : Data) (x y : Loss) (w : ℝ) : Prop where
  left : FanSide t.a x t.n t.a.c t.u t.ab t.da (t.left-w) (t.b.o-t.z) t.b.c
  right : FanSide t.b y t.n t.a.c t.u t.bd t.ab (t.left-w) (t.a.o-t.z) t.a.c

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {a b c j x y z : V}
    {B : Finset V} {m i q : ℕ}

theorem fan_side (h : GreedyTriangle F x y z) (crit : EdgeCritical G 5)
    (scr : Screened G F) (low : totalCost F 4 < 0.3949*(Fintype.card V : ℝ)^2)
    (s : ShoreData G F a (shore F a b c) m i q) (ch : Chargeable F x y z a (shore F a b c))
    (sub : B ⊆ exterior F a b c) (see : ∀ p ∈ B, F.Adj j p) (adj : j = b ∨ j = c) :
    FanSide (side F a b c m i q) (losses G F a b c m q) (Fintype.card V+2)
      (cost F 4 x) (common3 F a b c).card (between F a b c) (between F c a b)
      (exteriorFree F x y z) B.card (cost F 4 j) := by
  let A := shore F a b c
  have pay := s.reach_estimate scr.le (M := (holes F A B : ℝ)) (by
    have mono := holes_mono (F := F) le_rfl (Subset.refl A) sub
    exact (Nat.cast_le.mpr mono).trans (le_add_of_nonneg_right (by positivity)))
  have bound : (holes F A B : ℝ) ≤ (side F a b c m i q).available
      (losses G F a b c m q) (common3 F a b c).card (between F a b c) (between F c a b) := by
    simp only [Side.available,Side.demand,Side.targets,side,losses,between]
    rw [holes_reverse F (shore F c a b),shore_swap F a c b]
    linarith only [pay]
  intro k l hk hl
  have price := single_price h crit scr low ch sub see adj hk hl
  dsimp only at price
  exact price.trans (add_le_add (mul_le_mul_of_nonneg_left
    (sub_le_sub (add_le_add (add_le_add bound le_rfl) le_rfl) le_rfl) (by positivity)) le_rfl)

theorem fan_of_shores (h : GreedyTriangle F a b c) (crit : EdgeCritical G 5)
    (scr : Screened G F) (low : totalCost F 4 < 0.3949*(Fintype.card V : ℝ)^2)
    {m₁ b₁ q₁ m₂ b₂ q₂ m₃ b₃ q₃ : ℕ}
    (u₁ : ShoreData G F a (shore F a b c) m₁ b₁ q₁)
    (u₂ : ShoreData G F b (shore F b c a) m₂ b₂ q₂) :
    Fan (graphData F a b c m₁ b₁ q₁ m₂ b₂ q₂ m₃ b₃ q₃)
      (losses G F a b c m₁ q₁) (losses G F b c a m₂ q₂)
      (extraCost F (common3 F a b c) (cost F 4 c)) := by
  have first : singleView F b c a ⊆ exterior F a b c := by
    intro v hv
    obtain ⟨_,neg,miss⟩ := mem_singleView.mp hv
    exact mem_sdiff.mpr ⟨(mem_absent F).mpr miss,fun m => neg ((mem_shore F).mp m).2.2.2⟩
  have second : singleView F a b c ⊆ exterior F b c a := by
    intro v hv
    obtain ⟨_,miss,neg⟩ := mem_singleView.mp hv
    exact mem_sdiff.mpr ⟨(mem_absent F).mpr miss,fun m => neg ((mem_shore F).mp m).2.2.1⟩
  constructor
  · have price := fan_side h crit scr low u₁ h.chargeA first
      (fun _ hv => (mem_singleView.mp hv).1) (Or.inl rfl)
    rw [singleView_count,miss_rotate F a b c] at price
    rw [data_left,add_sub_cancel_right]
    exact price
  have price := fan_side h crit scr low u₂ h.chargeB second
    (fun _ hv => (mem_singleView.mp hv).1) (Or.inr rfl)
  rw [singleView_count,common3_rotate F a b c] at price
  rw [data_left,add_sub_cancel_right]
  exact price

end Erdos917.Accounts