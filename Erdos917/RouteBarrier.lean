import Erdos917.RouteDense
import Erdos917.ColumnMany

/-!
# A dense rectangle that fails both sampling tests after every permitted deletion
-/

namespace Erdos917.ColumnElim
open Finset Module Submodule
open scoped Classical

open SimpleGraph Profile Crossing Rooted EdgeRows

variable {V : Type*} {G F : SimpleGraph V} {X Y S T : Finset V}
  {x y : V} {k t m : ℕ} {δ ε : ℝ}

variable [Fintype V] {w : ℝ}

/-- Each dense subrectangle in the conclusion defeats every sample
size and both orientations. The rank and private set test also fails
on the original two links. -/
def Barrier (G F : SimpleGraph V) (X Y : Finset V) (t : ℕ) (d w : ℝ) : Prop :=
  ¬ Joint G X Y t w ∧
  ∀ A B, Rooted.Trimmed X A t → Rooted.Trimmed Y B t →
    ∃ U ⊆ A, ∃ W ⊆ B, Disjoint U W ∧ Available G U W ∧
      2*d*(Fintype.card V:ℝ)^2 < Avoiding.count U W F.Adj ∧
      ∀ l : ℕ, 1 ≤ l → 2 ≤ (l:ℝ)*d → ¬ EitherWay G U W l (d/3)

theorem barrier_of_large (le : F ≤ G) (pos : 0 < δ) (size : 0 < Fintype.card V)
    (kp : 0 < k) (big : 8 ≤ (k:ℝ)*δ)
    (sq : w ≤ δ^2*Fintype.card V)
    (add : 2*((k:ℝ)+2)*t + w ≤ δ/2*Fintype.card V)
    (h : ¬ Small G F X Y t δ) : Barrier G F X Y t δ w := by
  refine ⟨fun j => h (small_rectangle le size j pos kp big sq add),?_⟩
  intro A B l r
  obtain ⟨U,ua,W,wb,dis,av,large⟩ := find_rectangle h l r
  exact ⟨U,ua,W,wb,dis,av,large,fun _ hl pay z => large.not_ge (z.count av le hl pos pay)⟩

noncomputable def blocked (G F : SimpleGraph V) (t : ℕ) (δ w : ℝ) (v a b : V) : ℝ :=
  if Barrier G F (link F v b) (link F v a) t δ w ∧
     Barrier G F (link F a v) (link F a b) t δ w ∧
     Barrier G F (link F b a) (link F b v) t δ w then 1 else 0

theorem barrier_transfer (le : F ≤ G) (pos : 0 < δ) (size : 0 < Fintype.card V)
    (kp : 0 < k) (big : 8 ≤ (k:ℝ)*δ)
    (sq : w ≤ δ^2*Fintype.card V)
    (add : 2*((k:ℝ)+2)*t + w ≤ δ/2*Fintype.card V) (v a b : V) :
    survivors G F t δ v a b ≤ blocked G F t δ w v a b := by
  unfold survivors blocked
  split
  · rename_i h
    rw [if_pos]
    exact ⟨barrier_of_large le pos size kp big sq add h.1,
      barrier_of_large le pos size kp big sq add h.2.1,
      barrier_of_large le pos size kp big sq add h.2.2⟩
  · split <;> norm_num


end Erdos917.ColumnElim
