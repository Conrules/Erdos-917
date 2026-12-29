import Erdos917.EdgePackLinks

/-!
# Avoiding forbidden vertices and edges at the same time
-/

namespace Erdos917.EdgePack
open SimpleGraph Finset
open scoped Classical

open Avoiding TraceFit Rooted EdgeRows Reuse

variable {V : Type*} {G : SimpleGraph V} {X Y : Finset V}
  {A : V → V → Prop} {Z : Finset (V × V)} {m k t : ℕ}


def restricted (X B : Finset V) (Z : Finset (V × V)) (x p : V) : Prop :=
  x ∈ X ∧ x ∉ B ∧ p ∉ B ∧ (x,p) ∉ Z

theorem away_split {S B : Finset V} (sub : X ⊆ S \ B) (G : SimpleGraph V)
    (Y : Finset V) (Z : Finset (V × V)) :
    Avoiding.count X Y (Remaining G X Y (fun p _ => p ∈ B)) ≤
      Avoiding.count X Y (Remaining G X Y (fun p x => ¬ restricted S B Z x p)) +
      Avoiding.count X Y (Remaining G X Y (paid Z)) := by
  unfold Avoiding.count
  simp only [← sum_add_distrib]
  refine sum_le_sum fun x hx => sum_le_sum fun y _ => ?_
  by_cases a : Remaining G X Y (fun p _ => p ∈ B) x y
  · obtain ⟨p,out,q,b⟩ := a
    obtain ⟨mem,off⟩ := mem_sdiff.mp (sub hx)
    have e : Remaining G X Y (fun p x => ¬ restricted S B Z x p) x y ∨
        Remaining G X Y (paid Z) x y := by
      by_cases used : (x,p) ∈ Z
      · exact .inr ⟨p,not_not.mpr used,q,b⟩
      exact .inl ⟨p,not_not.mpr ⟨mem,off,out,used⟩,q,b⟩
    split_ifs <;> first | norm_num1 <;> done | tauto
  split_ifs <;> norm_num

variable [Fintype V] {δ u : ℝ}

theorem paid_limit (crit : EdgeCritical G 5) (mb : MatchingBound G k)
    (sc : Scale (Fintype.card V) δ u m k t)
    (few : 2*(Z.card:ℝ) ≤ δ*Fintype.card V*u) (X Y : Finset V) :
    Avoiding.count X Y (Remaining G X Y (paid Z)) ≤ δ*(Fintype.card V:ℝ)^2 := by
  let D := (Fintype.card V:ℝ)/u
  have pos : 0 < D := div_pos sc.npos sc.pos
  have high := Reuse.budget (missed_routes G X Y (paid Z))
    (trace_residual (trace_of_matching crit mb X) _) (trace_of_matching crit mb Y) pos t
  push_cast at high
  apply le_of_mul_le_mul_right _ (pow_pos pos t)
  apply le_trans _ (scale sc.npos sc.pos few sc.first sc.second)
  change _ ≤ (Z.card:ℝ)*D*D^t + _ + _
  linarith only [high,mul_le_mul_of_nonneg_right (paid_cost G X Z)
    (show 0 ≤ D*D^t by positivity)]

theorem away_limit {S B : Finset V} (crit : EdgeCritical G 5) (mb : MatchingBound G k)
    (sc : Scale (Fintype.card V) δ u m k t) (sub : X ⊆ S \ B)
    (cap : Cap G (restricted S B Z) m)
    (few : 2*(Z.card:ℝ) ≤ δ*Fintype.card V*u) (Y : Finset V) :
    Avoiding.count X Y (Remaining G X Y (fun p _ => p ∈ B)) ≤
      2*δ*(Fintype.card V:ℝ)^2 := by
  have cheap := Draw.remainder (cap.residual crit X) (trace_of_matching crit mb Y)
    sc.density (Nat.cast_pos.mp sc.npos) sc.test
  linarith only [cheap,away_split sub G Y Z,paid_limit crit mb sc few X Y]

end Erdos917.EdgePack
