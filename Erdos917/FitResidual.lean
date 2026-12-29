import Erdos917.OutsideMean
import Erdos917.FitRows
import Erdos917.OutsideRectangle

/-!
# Charging only incidences without a linear representation
-/

namespace Erdos917.TraceFit
open Finset SimpleGraph Submodule Module
open scoped Classical

open Avoiding EdgeRows Rooted

variable {V : Type*} {G : SimpleGraph V} {X H Y S : Finset V}
  {P : V → V → Prop} {m k : ℕ} {δ : ℝ}


/-- A private selection whose chosen incidences all lie outside P. -/
def Residual (G : SimpleGraph V) (X : Finset V) (P : V → V → Prop) (m : ℕ) : Prop :=
  ∀ S ⊆ X, (∀ x ∈ S, ∃ p, ¬ P p x ∧ G.Adj x p ∧
    ∀ z ∈ S, G.Adj z p → z = x) → S.card ≤ m

theorem Residual.mono (h : Residual G X P m) (sub : S ⊆ X) : Residual G S P m :=
  fun _ inc => h _ (inc.trans sub)

def Remaining (G : SimpleGraph V) (X Y : Finset V) (P : V → V → Prop) (x y : V) : Prop :=
  ∃ p, ¬ P p x ∧ ∃ q, Cert G X Y p q x y

noncomputable def uncovered (G : SimpleGraph V) (X Y : Finset V) (P : V → V → Prop) (y : V) :=
  X.filter fun x => Remaining G X Y P x y

theorem uncovered_square (lim : Residual G X P m) (Y : Finset V) (y : V) :
    ((uncovered G X Y P y).card : ℝ)^2 ≤
      m*volume (Related G Y y) (uncovered G X Y P y) := by
  apply square_bound (fun _ => .inl rfl) (fun b => related_flip b)
  intro T sub ind
  refine lim T (sub.trans (filter_subset _ _)) ?_
  intro x hx
  obtain ⟨_,p,out,q,b⟩ := mem_filter.mp (sub hx)
  refine ⟨p,out,b.1.2.1.symm,?_⟩
  intro z hz zp
  obtain ⟨mem,_,_,_,other⟩ := mem_filter.mp (sub hz)
  exact (ind x hx z hz (no_rectangle b mem other.1.2.2.2.2 zp)).symm

theorem residual_moment (left : Residual G H P m) (right : TraceBound G Y k) :
    (∑ y ∈ Y, ((uncovered G H Y P y).card : ℝ)^2) ≤
      m*((Y.card : ℝ)*H.card + (H.card : ℝ)^2*k) := by
  have one (y : V) (_ : y ∈ Y) :
      ((uncovered G H Y P y).card : ℝ)^2 ≤ m*((H.card : ℝ) + singles G H Y y) := by
    apply (uncovered_square left _ _).trans
    have sub : uncovered G H Y P y ⊆ H := filter_subset _ _
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    exact (related_bound G Y y sub).trans (add_le_add (Nat.cast_le.mpr (card_le_card sub)) le_rfl)
  have b := sum_le_sum one
  rw [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul] at b
  exact b.trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (singles_bound right H)) (Nat.cast_nonneg _))

variable [Fintype V]

theorem residual_count (l : Residual G X P m) (r : TraceBound G Y k) (pos : 0 < δ)
    (size : 0 < Fintype.card V) (fit : (m:ℝ)*(1+k) ≤ δ^2*Fintype.card V) :
    Avoiding.count X Y (Remaining G X Y P) ≤ δ*(Fintype.card V:ℝ)^2 := by
  rw [count_flip]
  simp only [Avoiding.count,sum_boole]
  change (∑ y ∈ Y, ((uncovered G X Y P y).card : ℝ)) ≤ _
  let d := δ*(Fintype.card V:ℝ)
  have enough := (residual_moment l r).trans (Avoiding.normalize X Y fit)
  have one (y : V) (_ : y ∈ Y) :
      2*d*((uncovered G X Y P y).card : ℝ) ≤ ((uncovered G X Y P y).card : ℝ)^2+d^2 := by
    linarith only [sq_nonneg (((uncovered G X Y P y).card : ℝ)-d)]
  have all := sum_le_sum one
  rw [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul] at all
  have len := mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (card_le_univ Y) : (Y.card:ℝ) ≤ Fintype.card V) (sq_nonneg d)
  have dp : 0 < d := mul_pos pos (Nat.cast_pos.mpr size)
  apply le_of_mul_le_mul_left _ (show 0 < 2*d by positivity)
  unfold d at all len ⊢
  linarith only [enough,all,len]


end Erdos917.TraceFit
