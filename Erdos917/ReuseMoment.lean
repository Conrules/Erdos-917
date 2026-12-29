import Erdos917.ReuseVolume

/-!
# Moments of the best available witness, including overlapping menus
-/

namespace Erdos917.Reuse
open SimpleGraph Finset
open scoped Classical

open Draw Avoiding TraceFit EdgeRows Rooted

variable {V I : Type*} {G : SimpleGraph V} {X Y : Finset V}
  {P : V → V → Prop} {m k t : ℕ} {D : ℝ}


theorem row_iff {x y : V} {f : I → V} :
    x ∈ rows G X Y P y f ↔ x ∈ X ∧
      ∃ p, ¬ P p x ∧ y ∈ columns G X Y x p ∧ ∀ i, f i ∈ columns G X Y x p :=
  mem_filter

variable [Fintype V]

/-- A positive entry can request any lower bound on the number of columns
certified by a single remaining witness at the given edge. -/
def Admissible (G : SimpleGraph V) (X Y : Finset V) (P : V → V → Prop)
    (w : V → V → ℝ) : Prop :=
  ∀ x ∈ X, ∀ y ∈ Y, 0 < w x y →
    ∃ p, ¬ P p x ∧ y ∈ columns G X Y x p ∧ w x y ≤ (columns G X Y x p).card

theorem entry (I : Type*) [Fintype I] {x y : V} {p : V} (hx : x ∈ X) (off : ¬ P p x)
    (one : y ∈ columns G X Y x p) (pos : 0 ≤ D) (enough : D ≤ (columns G X Y x p).card) :
    D^Fintype.card I ≤
      ∑ f : I → V, if x ∈ rows G X Y P y f then (1:ℝ) else 0 := by
  apply (pow_le_pow_left₀ pos enough _).trans
  rw [← tuple_sum I]
  refine sum_le_sum fun f _ => ?_
  by_cases h : ∀ i, f i ∈ columns G X Y x p
  · rw [if_pos h,if_pos (show x ∈ rows G X Y P y f from row_iff.mpr ⟨hx,p,off,one,h⟩)]
  rw [if_neg h]
  split <;> norm_num

theorem weighted {w : V → V → ℝ} (left : Residual G X P m) (right : TraceBound G Y k)
    (ok : Admissible G X Y P w) (t : ℕ) :
    (∑ x ∈ X, ∑ y ∈ Y, if 0 < w x y then w x y ^ t else 0) ≤
      m*(Y.card:ℝ)^(t+1) + (X.card:ℝ)^2*(k:ℝ)^(t+1) := by
  have upper := all_rows (Fin t) left right
  rw [Fintype.card_fin] at upper
  apply le_trans _ upper
  rw [sum_comm]
  refine sum_le_sum fun y hy => ?_
  have eq (f : Fin t → V) :
      ((rows G X Y P y f).card:ℝ) = ∑ x ∈ X, if x ∈ rows G X Y P y f then (1:ℝ) else 0 := by
    have sub : rows G X Y P y f ⊆ X := fun _ h => (row_iff.mp h).1
    have e : X.filter (fun x => x ∈ rows G X Y P y f) = rows G X Y P y f := by
      ext x
      exact mem_filter.trans (and_iff_right_of_imp (fun h => sub h))
    rw [sum_boole,e]
  simp_rw [eq]
  conv_rhs => rw [sum_comm]
  refine sum_le_sum fun x hx => ?_
  by_cases h : 0 < w x y
  · obtain ⟨p,off,one,d⟩ := ok x hx y hy h
    simpa only [if_pos h,Fintype.card_fin] using entry (Fin t) hx off one h.le d
  rw [if_neg h]
  exact sum_nonneg fun _ _ => by split <;> norm_num

end Erdos917.Reuse
