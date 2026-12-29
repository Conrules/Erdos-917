import Erdos917.ShiftRow

/-!
# A rectangle inequality with the two coordinate intercepts
-/

namespace Erdos917
open Finset SimpleGraph
open scoped Classical

variable {V : Type*} [Fintype V] {F G : SimpleGraph V} {W B D : Finset V}
    {a b z : V} {m i q : ℕ}

theorem rank_intercepts {x y a b p q M : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (ha : a-p ≤ x) (hb : b-q ≤ y)
    (prod : x*y ≤ M) :
    max 0 a * max 0 b ≤ M + max 0 b*p + max 0 a*q := by
  let A := max 0 a
  let B := max 0 b
  have pa : 0 ≤ A := le_max_left _ _
  have pb : 0 ≤ B := le_max_left _ _
  have lb : B-q ≤ y :=
    sub_le_iff_le_add.mpr (max_le (add_nonneg hy hq) (sub_le_iff_le_add.mp hb))
  have la : A-p ≤ x :=
    sub_le_iff_le_add.mpr (max_le (add_nonneg hx hp) (sub_le_iff_le_add.mp ha))
  change A*B ≤ M+B*p+A*q
  rcases le_total 0 (A-p) with h | h
  · have t := (mul_le_mul_of_nonneg_left lb h).trans (mul_le_mul_of_nonneg_right la hy)
    linarith only [t,prod,mul_nonneg hp hq]
  linarith only [mul_nonneg hx hy,prod,mul_nonneg pa hq,mul_nonpos_of_nonpos_of_nonneg h pb]

theorem trimmed_shift (crit : EdgeCritical G 5) (pair : Coupled G F) (le : F ≤ G)
    (ab : F.Adj a b) (az : F.Adj a z) (bz : F.Adj b z)
    (left : ∀ x ∈ W, x ≠ a ∧ ¬F.Adj a x ∧ F.Adj b x)
    (right : ∀ x ∈ B, x ≠ b ∧ ¬F.Adj b x ∧ F.Adj a x)
    (floor : ∀ x ∈ W, cost F 4 a ≤ cost F 4 x)
    (s : ShoreData G F b B m i q) :
    ∃ r : ℝ, 0 ≤ r ∧ 2*r+lackIn F W z ≤ W.card ∧
      r*(2*(Fintype.card V+2)-2*cost F 4 a-2*cost F 4 b-cost F 4 z) ≤
        extraCost F W (cost F 4 a) ∧
      ∃ x y : ℝ, 0 ≤ x ∧ 0 ≤ y ∧
        2*(W.card : ℝ)-cost F 4 a-2*lackIn F W z-r ≤ x ∧
        2*(B.card : ℝ)-cost F 4 b-m-2*lackIn F B z ≤ y ∧
        x*y ≤ holes F W B := by
  let P := W.filter (F.Adj z)
  have sub : P ⊆ W := filter_subset _ _
  obtain ⟨r,hr,cap,bill,x,y,hx,hy,lx,ly,prod⟩ :=
    shift_row crit pair le ab az bz (fun x hx => left x (sub hx)) right
      (fun x hx => floor x (sub hx)) s
  have eq : (P.card : ℝ)+lackIn F W z = W.card := by
    exact_mod_cast card_filter_add_card_filter_not (s:=W) (F.Adj z)
  have zero : lackIn F P z = 0 := by
    apply card_eq_zero.mpr
    ext w
    simp [P]
  rw [zero,Nat.cast_zero] at lx
  refine ⟨r,hr,by linarith only [cap,eq],bill.trans ?_,x,y,hx,hy,?_,ly,?_⟩
  · exact sum_le_sum_of_subset_of_nonneg sub fun x hx _ => sub_nonneg.mpr (floor x hx)
  · linarith only [lx,eq]
  exact prod.trans (Nat.cast_le.mpr (holes_mono le_rfl sub (Subset.refl B)))

end Erdos917
