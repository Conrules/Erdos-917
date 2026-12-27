import Erdos917.PairStar

/-!
# Removing the choice of the smaller of two prices
-/

namespace Erdos917.Demand
open SimpleGraph Finset
open scoped Classical

noncomputable def margin (j l w h R r : ℝ) :=
  j*(4*R+3*(r-w)^2-4*r*h)+(l-j*r-h)^2

theorem envelope {j l w h R x y : ℝ} (hj : 0 ≤ j)
    (both : ∀ r : ℝ, r ≤ x → r ≤ y → 0 ≤ margin j l w h R r) :
    0 ≤ (j+3)*margin j l w h R x+j*((j+3)*y-(3*w+h+l))^2 := by
  rcases le_total x y with xy | yx
  · exact add_nonneg (mul_nonneg (by positivity) (both x le_rfl xy)) (by positivity)
  have base := mul_nonneg (by positivity : 0 ≤ j+3) (both y yx le_rfl)
  have err := mul_nonneg hj (sq_nonneg ((j+3)*x-(3*w+h+l)))
  unfold margin at base ⊢
  linarith only [base,err]

variable {V : Type*} [Fintype V] {F G : SimpleGraph V} {a b c : V}
    {m i q τ : ℕ} {u H k v : ℝ}

theorem pair_envelope (s : ShoreData G F a (shore F a b c) m i q)
    (t : AnchorTriple F a b c) (crit : EdgeCritical G 5) (pair : Coupled G F)
    (le : F ≤ G) (rate : TriangleRate F τ) (lim : τ ≤ 800)
    (minimum : ∀ x, u ≤ cost F 4 x)
    (floor : ∀ x ∈ shore F a b c, cost F 4 a ≤ cost F 4 x)
    (other : ∀ x ∈ singleView F b c a, cost F 4 a ≤ cost F 4 x)
    (third : ∀ x ∈ shore F c a b, cost F 4 c ≤ cost F 4 x)
    (budget : extraCost F (singleView F b c a) (cost F 4 a) ≤ H)
    (hk : 0 ≤ k) (top : k ≤ 3) (prop : (3+2*k)*v = 3*k) :
    let h := ((shore F a b c).card : ℝ)-q-m-(overlap F a b+5 : ℝ)
    let d := 2*((shore F a b c).card : ℝ)+(singleView F b c a).card+
      (shore F c a b).card-2*cost F 4 a-3*m
    let R := extraCost F (shore F a b c) (cost F 4 a)-m*pairPrice F a b c+
      H+k*extraCost F (shore F c a b) (cost F 4 c)
    let x := u+(τ : ℝ)/1000*(Fintype.card V+2)-2*cost F 4 a-cost F 4 b
    let y := v*pairPrice F a b c
    ∀ j l w : ℝ, 0 ≤ j → 0 ≤ l → w ≤ d →
      0 ≤ (j+3)*margin j l w h R x+j*((j+3)*y-(3*w+h+l))^2 := by
  intro h d R x y j l w hj hl hw
  apply envelope hj
  intro r rx ry
  have fit : 3*r ≤ k*(3*pairPrice F a b c-2*r) := by
    have step := mul_le_mul_of_nonneg_left ry (by positivity : 0 ≤ 3+2*k)
    unfold y at step
    linarith only [step,congrArg (fun z => z*pairPrice F a b c) prop]
  exact s.paired_tangent t crit pair le rate lim minimum floor other third budget
    rx hk top fit j l w hj hl hw

end Erdos917.Demand