import Erdos917.ExpandedFlow

/-!
# Two sets of row prices with the same missing-pair counts
-/

namespace Erdos917.Accounts
open SimpleGraph Finset
open scoped Classical

variable {τ : ℕ}

def ExpandedSet (τ : ℕ) (t : Data) (x y z : Loss) (L R : ℝ) : Prop :=
  let X := t.b.o-t.z
  let Y := t.a.o-t.z
  ∃ O P U V T S Z p q r h : ℝ,
    ExpandedFlow τ t.n t.a.c t.a.c t.b.c t.d.c t.a.y t.b.y t.d.y
      X t.a.m t.a.D t.d.D L x.J z.J t.ab t.bd t.da O U V T Z p q ∧
    ExpandedFlow τ t.n t.a.c t.b.c t.a.c t.d.c t.b.y t.a.y t.d.y
      Y t.b.m t.b.D t.d.D R y.J z.J t.ab t.da t.bd P V U S Z r h ∧
    t.d.y*(t.d.c+(t.a.y+X)+(t.b.y+Y)-t.n)+t.d.D+z.J ≤ t.da+T+t.bd+S ∧
    0 ≤ U ∧ 0 ≤ V ∧ 0 ≤ T ∧ 0 ≤ S ∧ 0 ≤ Z

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {a b c : V}

set_option maxHeartbeats 1600000 in
theorem expanded_set (h : GreedyTriangle F a b c) (crit : EdgeCritical G 5)
    (scr : Screened G F) (rate : TriangleRate F τ) (lim : τ ≤ 800) {m₁ b₁ q₁ m₂ b₂ q₂ : ℕ}
    (u₁ : ShoreData G F a (shore F a b c) m₁ b₁ q₁)
    (u₂ : ShoreData G F b (shore F b c a) m₂ b₂ q₂) (m₃ b₃ q₃ : ℕ) :
    ExpandedSet τ (graphData F a b c m₁ b₁ q₁ m₂ b₂ q₂ m₃ b₃ q₃)
      (losses G F a b c m₁ q₁) (losses G F b c a m₂ q₂) (losses G F c a b m₃ q₃)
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
  have t := h.toAnchorTriple
  let A := shore F a b c
  let B := shore F b c a
  let D := shore F c a b
  let X := singleView F b c a
  let Y := singleView F a b c
  have dis : Disjoint A X := by
    simp only [A,X,Finset.disjoint_left,mem_shore,mem_singleView]
    tauto
  have sep : Disjoint B Y := by
    simp only [B,Y,Finset.disjoint_left,mem_shore,mem_singleView]
    tauto
  have keep : Disjoint (D ∪ (A ∪ X) ∪ (B ∪ Y)) {a,b} := by
    rw [Finset.disjoint_left]
    intro z hz hab
    simp only [mem_insert,mem_singleton] at hab
    rcases hab with rfl | rfl <;>
      simp only [D,A,X,B,Y,mem_union,mem_shore,mem_singleView] at hz <;>
      simp_all only [t.ab,t.ab.symm,t.ac.symm,t.bc.symm,SimpleGraph.irrefl,
        not_true_eq_false,not_false_eq_true,ne_eq,or_false,and_false,false_and]
  have dw : Disjoint D (A ∪ X) := by
    simp only [D,A,X,Finset.disjoint_left,mem_union,mem_shore,mem_singleView]
    tauto
  have db : Disjoint (D ∪ (A ∪ X)) (B ∪ Y) := by
    simp only [D,A,X,B,Y,Finset.disjoint_left,mem_union,mem_shore,mem_singleView]
    tauto
  have da : between F c a b = holes F D A := by
    unfold between A D
    rw [shore_swap F a c b]
  have db' : between F b c a = holes F D B := by
    unfold between D B
    rw [shore_swap F c b a,holes_reverse]
  have need := two_shores_need F t.ab.ne keep dw db
    (fun x hx => ((mem_shore F).mp hx).2.2) dis sep (cost F 4 c)
  rw [← da,← db'] at need
  unfold X Y at need
  rw [singleView_count,singleView_count,miss_rotate F a b c] at need
  obtain ⟨p,q,fwd⟩ := expanded_flow t crit scr u₁ rate lim h.first h.chargeA.inside
    (fun x _ => h.first x) feeA
  rw [singleView_count,miss_rotate F a b c] at fwd
  have rev : AnchorTriple F b a c := ⟨h.ab.symm,h.bc,h.ac⟩
  have floor := h.chargeB.inside
  rw [shore_swap F b c a] at floor u₂
  obtain ⟨r,k,bwd⟩ := expanded_flow rev crit scr u₂ rate lim h.first floor
    (fun _ hx => h.second _ ((mem_outNbr F).mpr (mem_singleView.mp hx).1)) feeB
  have swap : singleView F a c b = singleView F a b c := by
    ext p
    simp only [mem_singleView]
    tauto
  have swap' : singleView F b a c = singleView F b c a := by
    ext p
    simp only [mem_singleView]
    tauto
  rw [swap,swap',singleView_count,shore_swap F b a c,shore_swap F a c b,shore_swap F c b a,
    between_flip F b a c,between_flip F c b a,between_flip F a c b,
    holes_reverse F (shore F b c a) (singleView F b c a),
    holes_reverse F (singleView F a b c) (shore F a b c),
    holes_reverse F (singleView F a b c) (singleView F b c a)] at bwd
  exact ⟨_,_,_,_,_,_,_,p,q,r,k,fwd,bwd,need,Nat.cast_nonneg _,Nat.cast_nonneg _,
    Nat.cast_nonneg _,Nat.cast_nonneg _,Nat.cast_nonneg _⟩

end Erdos917.Accounts
