import Erdos917.PartPrice
import Erdos917.InternalPrice

/-!
# Propagating a uniform triangle price to a rectangle and a neighborhood

The parameter is the number of thousandths of the shifted order.
The graph estimates are independent of the way this price was proved.
-/

namespace Erdos917
open SimpleGraph Finset Accounts
open scoped Classical

variable {V : Type*} [Fintype V] {F : SimpleGraph V} {τ : ℕ}

def TriangleRate (F : SimpleGraph V) (τ : ℕ) : Prop :=
  ∀ {a b c : V} {p : ℝ}, AnchorTriple F a b c → (∀ x, p ≤ cost F 4 x) →
    p + (τ : ℝ)/1000 * (Fintype.card V+2) < cost F 4 a+cost F 4 b+cost F 4 c

section
variable {a b c j x y z : V} {A B : Finset V} {D k l : ℝ}

theorem TriangleRate.rectangle (h : GreedyTriangle F x y z) (rate : TriangleRate F τ)
    (ch : Chargeable F x y z a (shore F a b c)) (sub : B ⊆ exterior F a b c)
    (see : ∀ p ∈ B, F.Adj j p) (adj : j = b ∨ j = c)
    (inc : A ⊆ shore F a b c) (bound : extraCost F A (cost F 4 a) ≤ D)
    (hk : 0 ≤ k) (hl : 0 ≤ l) :
    let X := (A.card : ℝ)
    let Y := (B.card : ℝ)
    let H := ∑ p ∈ B, residualCost F x y z p
    let t := cost F 4 x + (τ : ℝ)/1000 * (Fintype.card V+2) - 2*cost F 4 a - cost F 4 j
    0 ≤ 4*k*l*((holes F A B : ℝ) + k*D + l*H-X*Y) + (k*X+l*Y-k*l*t)^2 := by
  intro X Y H t
  let f := fun p => cost F 4 p - cost F 4 a
  let g := residualCost F x y z
  have left (p) (hp : p ∈ A) : 0 ≤ f p := sub_nonneg.mpr (ch.inside p (inc hp))
  have bill (p) (hp : p ∈ A) (v) (hv : v ∈ B) (pv : F.Adj p v) :
      t ≤ f p + g v := by
    obtain ⟨_,_,bp,cp⟩ := (mem_shore F).mp (inc hp)
    have jp : F.Adj j p := adj.elim (fun e => e.symm ▸ bp) (fun e => e.symm ▸ cp)
    have tri : AnchorTriple F j p v := ⟨jp,see v hv,pv⟩
    have price := rate tri h.first
    have out := (ch.external v ((mem_absent F).mp (mem_sdiff.mp (sub hv)).1)
      (mem_sdiff.mp (sub hv)).2).2
    unfold t f g
    linarith only [price,out]
  have pay := holes_edge_price F A B f g t left (fun p _ => h.residual_nonneg p) bill
  apply priced_rectangle (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    ((sum_nonneg left).trans bound) (sum_nonneg fun p _ => h.residual_nonneg p)
    hk hl (Nat.cast_nonneg _)
  exact pay.trans (add_le_add (mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg _)) le_rfl)


end

variable {z : V} {A : Finset V} {b a k h U : ℝ}

theorem TriangleRate.group (rate : TriangleRate F τ)
    (minimum : ∀ v, a ≤ cost F 4 v) (floor : ∀ v ∈ A, b ≤ cost F 4 v)
    (adj : ∀ v ∈ A, F.Adj z v) (bill : extraCost F A b ≤ U) (hk : 0 ≤ k) (hh : 0 ≤ h) :
    let T := a + (τ : ℝ)/1000 * (Fintype.card V+2)-2*b-cost F 4 z
    0 ≤ 4*h*(2*k*U-internalArcs F A)+((1+h)*A.card-k*h*T)^2 := by
  intro T
  have pay (x) (hx : x ∈ A) (y) (hy : y ∈ A) (xy : F.Adj x y) :
      T ≤ cost F 4 x-b + (cost F 4 y-b) := by
    have triple : AnchorTriple F z x y := ⟨adj x hx,adj y hy,xy⟩
    unfold T
    linarith only [rate triple minimum]
  have non : 0 ≤ extraCost F A b := sum_nonneg fun v hv => sub_nonneg.mpr (floor v hv)
  refine internal_tangent (Nat.cast_nonneg _) (non.trans bill) ?_ ?_ hk hh
  · unfold internalArcs
    rw [sq]
    exact sub_le_self _ (Nat.cast_nonneg _)
  exact (charge_internal F _ _ _ floor pay).trans (mul_le_mul_of_nonneg_left bill (by positivity))

end Erdos917