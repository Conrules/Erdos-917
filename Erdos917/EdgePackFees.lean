import Erdos917.EdgePackSplit
import Erdos917.ReuseTest
import Erdos917.DrawBudget

/-!
# Many witness edges must have been exhausted by a maximal packing
-/

namespace Erdos917.EdgePack
open SimpleGraph Finset
open scoped Classical

open Avoiding TraceFit Rooted EdgeRows Reuse

variable {V : Type*} {G : SimpleGraph V} {X Y : Finset V}
  {A : V → V → Prop} {Z : Finset (V × V)} {m k t : ℕ}


variable [Fintype V] {δ D u : ℝ} {l : ℕ}

theorem demand (crit : EdgeCritical G 5) (mb : MatchingBound G k)
    (ok : Offers G X Y A) (dp : 0 < δ)
    (dense : 2*δ*(Fintype.card V:ℝ)^2 < Avoiding.count X Y G.Adj)
    (np : 0 < Fintype.card V)
    (test : Draw.Pass (Fintype.card V) δ (30*m) (30*k))
    (pack : Packed G A m l Z) (cap : Cap G (free A Z) m) (pos : 0 < D) (t : ℕ) :
    δ*(Fintype.card V:ℝ)^2*D^t <
      (Z.card:ℝ)*D*D^t + 30*k*(Fintype.card V:ℝ)^(t+1) +
      (Fintype.card V:ℝ)^2*(30*(k:ℝ))^(t+1) := by
  have right := trace_of_matching crit mb Y
  have cheap : Avoiding.count X Y (Remaining G X Y (unused A Z)) ≤ δ*(Fintype.card V:ℝ)^2 :=
    Draw.remainder (cap.residual crit X) right dp np test
  have more : δ*(Fintype.card V:ℝ)^2 < Avoiding.count X Y (Remaining G X Y (paid Z)) := by
    linarith only [cheap,dense,split pack ok]
  have high := Reuse.budget (missed_routes G X Y (paid Z))
    (trace_residual (trace_of_matching crit mb X) _) right pos t
  push_cast at high
  linarith only [high,mul_lt_mul_of_pos_right more (pow_pos pos t),
    mul_le_mul_of_nonneg_right (paid_cost G X Z) (show 0 ≤ D*D^t by positivity)]

omit [Fintype V] in
theorem scale {n M a : ℝ} (hn : 0 < n) (hu : 0 < u)
    (fee : 2*a ≤ δ*n*u) (one : 4*M*u^t ≤ δ*n)
    (two : 4*M^(t+1)*u^t ≤ δ*n^t) :
    a*(n/u)*(n/u)^t + M*n^(t+1)+n^2*M^(t+1) ≤ δ*n^2*(n/u)^t := by
  have eq : n/u*u = n := div_mul_cancel₀ _ hu.ne'
  have e := mul_le_mul_of_nonneg_right fee (div_pos hn hu).le
  rw [mul_assoc (δ*n),mul_comm u,eq] at e
  apply le_of_mul_le_mul_right _ (pow_pos hu t)
  simp only [add_mul,mul_assoc _ ((n/u)^t),← mul_pow,eq]
  rw [pow_succ n t]
  linarith only [mul_le_mul_of_nonneg_right e (pow_nonneg hn.le t),
    mul_le_mul_of_nonneg_right one (show 0 ≤ n^t*n by positivity),
    mul_le_mul_of_nonneg_right two (sq_nonneg n)]

/-- No assumption on a representation is made. Even a prescribed choice of
one left witness per edge can be used as the filter. -/
theorem many (crit : EdgeCritical G 5) (mb : MatchingBound G k)
    (ok : Offers G X Y A) (dp : 0 < δ)
    (dense : 2*δ*(Fintype.card V:ℝ)^2 < Avoiding.count X Y G.Adj)
    (np : 0 < Fintype.card V)
    (test : Draw.Pass (Fintype.card V) δ (30*m) (30*k))
    (hu : 0 < u) (first : 4*(30*(k:ℝ))*u^t ≤ δ*Fintype.card V)
    (second : 4*(30*(k:ℝ))^(t+1)*u^t ≤ δ*(Fintype.card V:ℝ)^t) :
    ∃ l Z, Packed G A m l Z ∧ δ*Fintype.card V*u < 4*((m:ℝ)+1)*l := by
  obtain ⟨l,Z,pack,cap⟩ := maximal G A m
  refine ⟨l,Z,pack,?_⟩
  have npos : 0 < (Fintype.card V:ℝ) := Nat.cast_pos.mpr np
  have d := demand crit mb ok dp dense np test pack cap (div_pos npos hu) t
  have sz : (Z.card:ℝ) ≤ 2*((m:ℝ)+1)*l := by exact_mod_cast pack.size
  by_contra! small
  exact d.not_ge (scale npos hu (by linarith only [sz,small]) first second)

end Erdos917.EdgePack
