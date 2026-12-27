import Erdos917.PrivateLink

/-!
# Joint cost of a batch and a private common neighborhood

Select a private edge maximizing the retained link size. The cost
of the batch is bounded below using this maximum, and the cost of
the same link is added on a disjoint set.
-/

namespace Erdos917
open Finset SimpleGraph EdgeRows
open scoped Classical

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {a : V}
    {A T X : Finset V} {p : V → V} {b d : ℝ}

theorem PrivateBatch.link_payment (w : PrivateBatch G F a A T X p)
    (scr : Screened G F) (crit : EdgeCritical G 5)
    (minimum : ∀ z, b ≤ cost F 4 z) (inside : ∀ z ∈ A, d ≤ cost F 4 z) (pos : X.Nonempty) :
    let f := (X.card : ℝ)
    let r := (T.card : ℝ)
    let C := (∑ z ∈ X, cost F 4 z) + ∑ z ∈ X.image p, cost F 4 z
    ∃ t : ℝ, f*((Fintype.card V+2 : ℝ)+r-t) + f^2/4 ≤ C ∧
      t^2 - b*t + Fintype.card V*b + C + (r-f)*d - (r+f)*b ≤
        totalCost F 4 + 0.0001*(Fintype.card V : ℝ)^2 := by
  obtain ⟨x,hx,top⟩ := X.exists_max_image (fun y => (link F y (p y)).card) pos
  obtain ⟨t,cap,price⟩ :=
    scr.link_with_reserve (w.edge _ hx) minimum (w.away hx)
  refine ⟨t,w.capped_total scr.le crit scr.toCoupled (fun y hy =>
    (Nat.cast_le.mpr (top y hy)).trans cap),?_⟩
  linarith only [price,w.on_targets (b := b) inside]

/-- Eliminate the unknown link size after the two costs have
been combined. No division by the size of the batch is needed. -/
theorem joint_link_price {n b d g r f C D B t k : ℝ}
    (lower : f*(n+r-t)+f^2/4 ≤ C)
    (joint : t^2-b*t+n*b+C+(r-f)*d-(r+f)*b ≤ D)
    (budget : C-f*(d+g) ≤ B) (hk : 0 ≤ k) :
    0 ≤ 4*(D-n*b-r*(d-b)-f*(g-b)+k*B) + (b+(1+k)*f)^2 -
      (1+k)*(4*f*(n+r-d-g)+f^2) := by
  linarith only [joint,mul_le_mul_of_nonneg_left budget hk,
    mul_le_mul_of_nonneg_left lower (add_nonneg zero_le_one hk),sq_nonneg (2*t-b-(1+k)*f)]

end Erdos917