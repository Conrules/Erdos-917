import Erdos917.Placement
import Erdos917.ShiftCollect

/-!
# Missing pairs on both sides of the enlarged shore

The bound includes all missing pairs between the enlarged shore
and the opposite one, so that it remains valid when the third
anchor is changed in the rank estimate.
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {a b c : V}
    {m i q : ℕ} {u S H : ℝ} {A X D B : Finset V}

theorem both_after_removal
    (dw : Disjoint D (A ∪ X)) (db : Disjoint (D ∪ (A ∪ X)) B)
    {R : Finset V} {p : ℝ} (dis : Disjoint A X) (sub : R ⊆ A)
    (size : (R.card : ℝ) = A.card-2*p) (d : ℝ) :
    let g := (A.card : ℝ)+X.card
    (holes F D (A ∪ X) : ℝ)+holes F (A ∪ X) B-g*(d-g)-shoreArcs F A-4*p*X.card ≤
      extraCost F A d + extraCost F X d + internalArcs F (R ∪ X) := by
  intro g
  have right := flow_budget F dw db _ (Subset.refl _) d
  rw [card_union_of_disjoint dis,Nat.cast_add,extraCost,sum_union dis] at right
  unfold g extraCost
  linarith only [right,arcs_after_removal F dis sub size,
    Nat.cast_nonneg (α := ℝ) A.card,Nat.cast_nonneg (α := ℝ) X.card]

theorem shift_budget (t : AnchorTriple F a b c)
    (crit : EdgeCritical G 5) (scr : Screened G F)
    (low : totalCost F 4 < 0.3949*(Fintype.card V : ℝ)^2)
    (eq : A = shore F a b c) (s : ShoreData G F a A m i q)
    (minimum : ∀ x, u ≤ cost F 4 x)
    (left : ∀ x ∈ A ∪ X, F.Adj b x)
    (floor : ∀ x ∈ A ∪ X, cost F 4 a ≤ cost F 4 x)
    (budget : extraCost F X (cost F 4 a) ≤ H)
    (tot : S = cost F 4 a+cost F 4 b+cost F 4 c)
    (dw : Disjoint D (A ∪ X)) (db : Disjoint (D ∪ (A ∪ X)) B)
    (dis : Disjoint A X) :
    let g := (A.card : ℝ)+X.card
    let n := (Fintype.card V : ℝ)+2
    let e := cost F 4 a
    let f := cost F 4 b
    let U := extraCost F A e+H
    ∀ k h : ℝ, 0 ≤ k → 0 ≤ h →
      0 ≤ 4*h*((2*k+1)*U-2*k*m*(2*n-S-e-f)+g*(e-g)+shoreArcs F A+4*m*X.card-
        ((holes F D (A ∪ X) : ℝ)+holes F (A ∪ X) B))+
          ((1+h)*(g-2*m)-k*h*(u+0.758*n-2*e-f))^2 := by
  intro g n e f U k h hk hh
  subst A
  obtain ⟨R,sub,size,paid⟩ := s.rest t crit scr.toCoupled scr.le
    (fun x hx => floor x (mem_union_left _ hx))
  have need := both_after_removal (F := F) dw db dis sub size e
  have lim : extraCost F (R ∪ X) e ≤ U-m*pairPrice F a b c := by
    dsimp only [U,e] at ⊢
    unfold extraCost at paid budget ⊢
    rw [sum_union (dis.mono_left sub)]
    linarith only [paid,budget]
  have sub' := union_subset_union sub (Subset.refl X)
  have bound := internal_group crit scr low minimum
    (fun x hx => floor x (sub' hx)) (fun x hx => left x (sub' hx)) lim hk hh
  rw [card_union_of_disjoint (dis.mono_left sub),Nat.cast_add,size] at bound
  rw [tot]
  dsimp only [U,e,f,g,n] at bound need ⊢
  unfold pairPrice at bound
  linarith only [bound,mul_le_mul_of_nonneg_left (le_trans need
    (add_le_add (add_le_add le_rfl budget) le_rfl)) hh]

end Erdos917