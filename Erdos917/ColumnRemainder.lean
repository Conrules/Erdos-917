import Erdos917.ColumnPrivate

/-!
# Charging the product of two residual private-set bounds
-/

namespace Erdos917.ColumnElim
open Finset Module Submodule
open scoped Classical

open TraceFit Rooted Avoiding EdgeRows

variable {V : Type*} {G F : SimpleGraph V} {X Y : Finset V}
  {P Q : V → V → Prop} {b r m k t : ℕ} {x y p q : V}
  {U : Fin r → V × Fin b → ℚ}
  {H S : Finset V} {z : V} {δ : ℝ}

/-- Both chosen incidences lie outside the fitted families. -/
def Bare (G : SimpleGraph V) (X Y : Finset V) (P Q : V → V → Prop) (x y : V) : Prop :=
  ∃ p, ¬ P p x ∧ ∃ q, ¬ Q q y ∧ Cert G X Y p q x y

def Single (G : SimpleGraph V) (Y : Finset V) (Q : V → V → Prop) (x z y : V) : Prop :=
  y ∈ Y ∧ G.Adj x y ∧ G.Adj z y ∧
    ∃ q, ¬ Q q y ∧ G.Adj y q ∧ ∀ u ∈ Y, G.Adj x u → G.Adj z u → G.Adj u q → u = y

def Conflict (G : SimpleGraph V) (Y : Finset V) (Q : V → V → Prop) (y x z : V) : Prop :=
  x = z ∨ Single G Y Q x z y

theorem conflict_swap (h : Conflict G Y Q y x z) : Conflict G Y Q y z x := by
  rcases h with rfl | ⟨mem,s,t,q,no,yq,one⟩
  · exact Or.inl rfl
  exact .inr ⟨mem,t,s,q,no,yq,fun u hu zu xu => one u hu xu zu⟩

theorem exposed (miss : ¬ Q q y) (e : Cert G X Y p q x y)
    (hz : z ∈ X) (zy : G.Adj z y) (zp : G.Adj z p) : Conflict G Y Q y x z := by
  by_cases xz : x = z
  · exact .inl xz
  obtain ⟨hx,px,hy,qy,xy⟩ := e.1
  refine .inr ⟨hy,xy,zy,q,miss,qy.symm,?_⟩
  intro u hu xu zu uq
  by_contra uy
  exact Bridge.noRectangle e (Ne.symm xz) uy ⟨hx,px,hu,uq.symm,xu⟩
    ⟨hz,zp.symm,hu,uq.symm,zu⟩ ⟨hz,zp.symm,hy,qy,zy⟩

theorem single_le (h : Residual G Y Q k) (x z : V) :
    (Y.filter fun y => Single G Y Q x z y).card ≤ k := by
  apply h _ (filter_subset _ _)
  intro y hy
  obtain ⟨_,_,_,_,q,no,yq,one⟩ := mem_filter.mp hy
  refine ⟨q,no,yq,?_⟩
  intro u hu
  obtain ⟨mem,_,xu,zu,_⟩ := mem_filter.mp hu
  exact one u mem xu zu

noncomputable def unitsSum (G : SimpleGraph V) (H : Finset V) (Y : Finset V) (Q : V → V → Prop) (y : V) : ℝ :=
  ∑ x ∈ H, ∑ z ∈ H, if Single G Y Q x z y then (1:ℝ) else 0

theorem conflict_volume (G : SimpleGraph V) (Y : Finset V) (y : V) (sub : S ⊆ H) :
    volume (Conflict G Y Q y) S ≤ S.card + unitsSum G H Y Q y := by
  have one (x : V) :
      ((near (Conflict G Y Q y) S x).card : ℝ) ≤
        1 + ∑ z ∈ H, if Single G Y Q x z y then (1:ℝ) else 0 := by
    let U := H.filter fun z => Single G Y Q x z y
    have inc : near (Conflict G Y Q y) S x ⊆ insert x U := by
      intro z hz
      obtain ⟨hs,eq|test⟩ := mem_filter.mp hz
      · exact mem_insert.mpr (.inl eq.symm)
      exact mem_insert.mpr (.inr (mem_filter.mpr ⟨sub hs,test⟩))
    have le := (card_le_card inc).trans (card_insert_le x U)
    rw [sum_boole,add_comm]
    exact_mod_cast le
  have bound := sum_le_sum (s := S) fun x _ => one x
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one] at bound
  apply bound.trans
  exact add_le_add le_rfl (sum_le_sum_of_subset_of_nonneg sub (fun x _ _ =>
    sum_nonneg fun z _ => by split <;> norm_num))

theorem single_sum (h : Residual G Y Q k) (H : Finset V) :
    ∑ y ∈ Y, unitsSum G H Y Q y ≤ (H.card : ℝ)^2*k := by
  have one (x z : V) :
      (∑ y ∈ Y, if Single G Y Q x z y then (1:ℝ) else 0) ≤ k := by
    rw [sum_boole]
    exact Nat.cast_le.mpr (single_le h x z)
  unfold unitsSum
  rw [sum_comm]
  calc
    _ ≤ ∑ _x ∈ H, ∑ _z ∈ H, (k:ℝ) := by
      refine sum_le_sum fun x _ => ?_
      rw [sum_comm]
      exact sum_le_sum fun z _ => one x z
    _ = _ := by simp only [sum_const,nsmul_eq_mul]; ring

noncomputable def secondRows (G : SimpleGraph V) (X Y : Finset V) (P Q : V → V → Prop) (y : V) :=
  X.filter fun x => Bare G X Y P Q x y

theorem second_square (lim : Residual G X P m) (Y : Finset V) (y : V) :
    ((secondRows G X Y P Q y).card : ℝ)^2 ≤
      m*volume (Conflict G Y Q y) (secondRows G X Y P Q y) := by
  apply square_bound (fun _ => .inl rfl) (fun b => conflict_swap b)
  intro T sub ind
  refine lim T (sub.trans (filter_subset _ _)) ?_
  intro x hx
  obtain ⟨_,p,out,q,miss,b⟩ := mem_filter.mp (sub hx)
  refine ⟨p,out,b.1.2.1.symm,?_⟩
  intro z hz zp
  obtain ⟨mem,_,_,_,_,other⟩ := mem_filter.mp (sub hz)
  exact (ind x hx z hz (exposed miss b mem other.1.2.2.2.2 zp)).symm

theorem second_moment (left : Residual G H P m) (right : Residual G Y Q k) :
    (∑ y ∈ Y, ((secondRows G H Y P Q y).card : ℝ)^2) ≤
      m*((Y.card : ℝ)*H.card + (H.card : ℝ)^2*k) := by
  have one (y : V) (_ : y ∈ Y) :
      ((secondRows G H Y P Q y).card : ℝ)^2 ≤ m*((H.card : ℝ) + unitsSum G H Y Q y) := by
    apply (second_square (Q := Q) left _ _).trans
    have sub : secondRows G H Y P Q y ⊆ H := filter_subset _ _
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    exact (conflict_volume G Y y sub).trans (add_le_add (Nat.cast_le.mpr (card_le_card sub)) le_rfl)
  have b := sum_le_sum one
  rw [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul] at b
  exact b.trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (single_sum right H)) (Nat.cast_nonneg _))

variable [Fintype V]

theorem remainder_bound (l : Residual G X P m) (r : Residual G Y Q k) (pos : 0 < δ)
    (size : 0 < Fintype.card V) (fit : (m:ℝ)*(1+k) ≤ δ^2*Fintype.card V) :
    Avoiding.count X Y (Bare G X Y P Q) ≤ δ*(Fintype.card V:ℝ)^2 := by
  rw [count_flip]
  simp only [Avoiding.count,sum_boole]
  change (∑ y ∈ Y, ((secondRows G X Y P Q y).card : ℝ)) ≤ _
  let d := δ*(Fintype.card V:ℝ)
  have enough := (second_moment l r).trans (Avoiding.normalize X Y fit)
  have one (y : V) (_ : y ∈ Y) :
      2*d*((secondRows G X Y P Q y).card : ℝ) ≤ ((secondRows G X Y P Q y).card : ℝ)^2+d^2 := by
    linarith only [sq_nonneg (((secondRows G X Y P Q y).card : ℝ)-d)]
  have all := sum_le_sum one
  rw [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul] at all
  have len := mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (card_le_univ Y) : (Y.card:ℝ) ≤ Fintype.card V) (sq_nonneg d)
  have dp : 0 < d := mul_pos pos (Nat.cast_pos.mpr size)
  apply le_of_mul_le_mul_left _ (show 0 < 2*d by positivity)
  unfold d at all len ⊢
  linarith only [enough,all,len]

end Erdos917.ColumnElim
