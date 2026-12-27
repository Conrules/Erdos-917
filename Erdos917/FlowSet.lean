import Erdos917.ClassFlow

/-!
# Both orientations of the truncated count
-/

namespace Erdos917.Accounts
open SimpleGraph Finset
open scoped Classical

structure FlowSet (t : Data) (z : Loss) (L R : ℝ) : Prop where
  left : LocalFlow t.n t.a.c t.a.c t.b.c t.d.c t.a.y t.b.y t.d.y
    (t.b.o-t.z) t.a.D t.d.D L z.J t.da t.bd
  right : LocalFlow t.n t.a.c t.b.c t.a.c t.d.c t.b.y t.a.y t.d.y
    (t.a.o-t.z) t.b.D t.d.D R z.J t.bd t.da

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {a b c : V}

theorem flow_set (h : GreedyTriangle F a b c) (crit : EdgeCritical G 5)
    (scr : Screened G F) (low : totalCost F 4 < 0.3949*(Fintype.card V : ℝ)^2)
    (m₁ b₁ q₁ m₂ b₂ q₂ m₃ b₃ q₃ : ℕ) :
    FlowSet (graphData F a b c m₁ b₁ q₁ m₂ b₂ q₂ m₃ b₃ q₃)
      (losses G F c a b m₃ q₃)
      (singlesBill F a b c (singleView F b c a)) (singlesBill F a b c (singleView F a b c)) := by
  have feeA : extraCost F (singleView F b c a) (cost F 4 a) ≤
      singlesBill F a b c (singleView F b c a) :=
    sum_le_sum fun _ hx => (residual_first (mem_singleView.mp hx).2.2).symm.le
  have feeB : extraCost F (singleView F a c b) (cost F 4 b) ≤
      singlesBill F a b c (singleView F a c b) := by
    apply sum_le_sum
    intro x hx
    obtain ⟨ax,_,bx⟩ := mem_singleView.mp hx
    exact (residual_second ax bx).symm.le
  constructor
  · have pay := local_flow h.toAnchorTriple crit scr low h.first h.chargeA.inside
      (fun x _ => h.first x) feeA
    rw [singleView_count,miss_rotate F a b c] at pay
    exact pay
  have rev : AnchorTriple F b a c := ⟨h.ab.symm,h.bc,h.ac⟩
  have floor := h.chargeB.inside
  rw [shore_swap F b c a] at floor
  have pay := local_flow rev crit scr low h.first floor
    (fun _ hx => h.second _ ((mem_outNbr F).mpr (mem_singleView.mp hx).1)) feeB
  have swap : singleView F a c b = singleView F a b c := by
    ext p
    simp only [mem_singleView]
    tauto
  rw [swap,singleView_count,shore_swap F b a c,shore_swap F a c b,shore_swap F c b a,
    between_flip F c b a,between_flip F a c b] at pay
  exact pay

end Erdos917.Accounts