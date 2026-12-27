import Erdos917.PrivateReserve
import Erdos917.CombinedLoss

/-!
# All three private matchings and one unspent common excess

The inequalities for the three matchings are alternatives. The
same exterior amount is an upper bound for each of them. We do
not add the charges of possibly intersecting witness sets.
-/

namespace Erdos917
open Finset SimpleGraph
open scoped Classical

variable {V : Type*} [Fintype V] {F G : SimpleGraph V} {a b c : V}

theorem GreedyTriangle.chargeA (h : GreedyTriangle F a b c) :
    Chargeable F a b c a (shore F a b c) := by
  refine ⟨fun x _ => h.first x,?_⟩
  intro x miss out
  refine ⟨?_,(residual_first miss).symm.le⟩
  simp only [fourParts,mem_union,out,false_or]
  simp [mem_common3,miss]

theorem GreedyTriangle.chargeB (h : GreedyTriangle F a b c) :
    Chargeable F a b c b (shore F b c a) := by
  refine ⟨fun x hx => h.second _ ((mem_outNbr F).mpr ((mem_shore F).mp hx).2.2.2),?_⟩
  intro x miss out
  constructor
  · rw [shore_swap F b c a] at out
    simp only [fourParts,mem_union,out,or_false]
    simp [mem_common3,miss]
  by_cases adj : F.Adj a x
  · exact (residual_second adj miss).symm.le
  rw [residual_first adj]
  linarith only [h.first b]

theorem GreedyTriangle.chargeD (h : GreedyTriangle F a b c) :
    Chargeable F a b c c (shore F c a b) := by
  constructor
  · intro x hx
    obtain ⟨_,_,ax,bx⟩ := (mem_shore F).mp hx
    exact h.third _ (by simp [ax,bx])
  intro x miss out
  refine ⟨?_,h.residual_upper x⟩
  simp only [fourParts,mem_union,out,or_false]
  simp [mem_common3,miss]

namespace Accounts

noncomputable def Side.batch (s : Side) (n a : ℝ) : ℝ :=
  (s.targets-s.m)*(a+0.2*n+s.targets-2*s.c) + (s.targets-s.m)^2/4

structure Reserved (t : Data) (x y z : Loss) (w : ℝ) : Prop extends Combined t x y z where
  non : 0 ≤ w
  quartet : 3*w ≥ t.u*(5*t.n-3*t.sum-t.z-3*t.d.c)
  mark : w ≥ t.u*(2*t.n-t.sum-t.a.c-t.d.c)
  reach : w ≥ t.u*(2*t.u+(t.a.q+t.b.q+t.d.q)-t.d.c) + (x.f+y.f+z.f)
  supply : w ≥ t.u*(t.n-2*(t.sum+t.u-t.n)-(t.a.m+t.b.m+t.d.m)+t.u-t.d.c) +
    (x.g+y.g+z.g)
  leftA : t.a.batch t.n t.a.c + w ≤ t.left + t.a.D
  leftB : t.b.batch t.n t.a.c + w ≤ t.left + t.b.D
  leftD : t.d.batch t.n t.a.c + w ≤ t.left + t.d.D

theorem reserve_cost {A : Finset V} {r s : ℝ} (F : SimpleGraph V)
    (price : ∀ z ∈ A, s ≤ cost F 4 z) :
    A.card * (s-r) ≤ extraCost F A r := by
  have pay := sum_le_sum (s := A) fun z hz => sub_le_sub (price z hz) (le_refl r)
  rwa [sum_const,nsmul_eq_mul] at pay

end Accounts
end Erdos917
