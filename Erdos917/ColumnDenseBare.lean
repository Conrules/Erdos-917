import Erdos917.ColumnScale

/-!
# A dense rectangle with residual witnesses on both shores
-/

namespace Erdos917.ColumnElim
open Finset Module Submodule
open scoped Classical

open TraceFit Rooted Avoiding EdgeRows Crossing

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {X Y B : Finset V}
  {P Q : V → V → Prop} {r m k t : ℕ} {x y p q u : V}
  {L K E δ ε : ℝ}

structure DenseBare (G : SimpleGraph V) (X Y : Finset V) (P Q : V → V → Prop)
    (t m r : ℕ) (δ : ℝ) : Prop where
  disjoint : Disjoint X Y
  covered : Available G X Y
  lf : Fits G X P t
  rf : Fits G Y Q t
  left : Residual G X P m
  right : Residual G Y Q r
  dense : δ*(Fintype.card V:ℝ)^2 < Avoiding.count X Y (Bare G X Y P Q)

omit [Fintype V] in
theorem Bare.interchange (e : Bare G X Y P Q x y) : Bare G Y X Q P y x := by
  obtain ⟨p,hp,q,hq,b⟩ := e
  exact ⟨q,hq,p,hp,b.flip⟩

theorem DenseBare.flip (h : DenseBare G X Y P Q t m r δ) :
    DenseBare G Y X Q P t r m δ := by
  refine ⟨h.disjoint.symm,h.covered.flip,h.rf,h.lf,h.right,h.left,?_⟩
  rw [count_flip]
  have eq : (fun x y => Bare G Y X Q P y x) = Bare G X Y P Q :=
    funext fun _ => funext fun _ => propext ⟨Bare.interchange,Bare.interchange⟩
  rw [eq]
  exact h.dense

theorem dense_residual (cover : Available G X Y)
    (lp : Fits G X P t) (rp : Fits G Y Q t)
    (lm : Residual G X P m) (rm : Residual G Y Q r)
    (kp : 0 < k) (big : 8 ≤ (k:ℝ)*δ)
    (add : 2*((k:ℝ)+2)*t + m + r ≤ δ/2*Fintype.card V)
    (gross : 2*δ*(Fintype.card V:ℝ)^2 < Avoiding.count X Y G.Adj) :
    δ*(Fintype.card V:ℝ)^2 < Avoiding.count X Y (Bare G X Y P Q) := by
  have l := pairs_real lp (private_sum rp rm) k
  have s := pairs_real rp (private_sum lp lm) k
  simp only [Nat.cast_add] at l s
  have p := split_rectangle P Q cover
  have pos : (0:ℝ) < k := Nat.cast_pos.mpr kp
  have h := mul_le_mul_of_nonneg_left p pos.le
  have a := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right add (Nat.cast_nonneg (Fintype.card V))) pos.le
  have b := mul_le_mul_of_nonneg_right big (sq_nonneg (Fintype.card V:ℝ))
  apply lt_of_mul_lt_mul_left _ pos.le
  linarith only [mul_lt_mul_of_pos_left gross pos,l,s,h,a,b]

theorem from_corner (le : F ≤ G) (bad : ¬ Small G F X Y t δ)
    (l : Reduced G X t m) (u : Reduced G Y t r)
    (kp : 0 < k) (big : 8 ≤ (k:ℝ)*δ)
    (add : 2*((k:ℝ)+2)*t + m + r ≤ δ/2*Fintype.card V) :
    ∃ U ⊆ X, ∃ W ⊆ Y, ∃ P Q, DenseBare G U W P Q t m r δ := by
  obtain ⟨A,P,ta,lp,lm⟩ := l
  obtain ⟨B,Q,tb,rp,rm⟩ := u
  obtain ⟨U,hU,W,hW,dis,cover,gross⟩ := find_rectangle bad ta tb
  exact ⟨U,hU.trans ta.1,W,hW.trans tb.1,P,Q,dis,cover,lp.mono hU,rp.mono hW,lm.mono hU,
    rm.mono hW,dense_residual cover (lp.mono hU) (rp.mono hW) (lm.mono hU) (rm.mono hW)
      kp big add (gross.trans_le (count_subgraph le _ _))⟩

end Erdos917.ColumnElim
