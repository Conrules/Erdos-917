import Erdos917.LinkShore
import Erdos917.PairShore

/-!
# Three private-link estimates for one greedy triangle

The third shore uses the second baseline for its external witnesses.
For the other shores the external baseline is their own anchor cost.
-/

namespace Erdos917.Accounts
open SimpleGraph Finset
open scoped Classical

def Side.privateLimit (s : Side) (n S a g j C H : ℝ) : Prop :=
  LinkAllowance n a s.c g s.targets (s.targets-s.m) C
    (H+s.D-s.m*(2*n-S-s.c-j))

structure LinkSet (t : Data) (w : ℝ) : Prop where
  first : t.a.privateLimit t.n t.sum t.a.c t.a.c t.b.c t.C (t.left-w)
  second : t.b.privateLimit t.n t.sum t.a.c t.b.c t.a.c t.C (t.left-w)
  third : t.d.privateLimit t.n t.sum t.a.c t.b.c t.a.c t.C (t.left-w)

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {a b c x y z j : V}
    {m i q : ℕ} {S g : ℝ}

theorem private_limit (h : GreedyTriangle F a b c) (crit : EdgeCritical G 5)
    (scr : Screened G F) (big : 2000000 ≤ (Fintype.card V : ℝ))
    (t : AnchorTriple F x y z) (s : ShoreData G F x (shore F x y z) m i q)
    (charge : Chargeable F a b c x (shore F x y z)) (adj : j = y ∨ j = z)
    (choice : g = cost F 4 x ∨ g = cost F 4 b) (cap : g ≤ Fintype.card V+2)
    (tot : S = cost F 4 x+cost F 4 y+cost F 4 z) :
    (side F x y z m i q).privateLimit (Fintype.card V+2) S (cost F 4 a) g (cost F 4 j)
      (totalCost F 4+2*cost F 4 c) (exteriorFree F a b c) := by
  apply s.link_allowance h crit scr big charge choice cap
    ((shore_anchors t.ab t.ac t.bc).binary crit scr.le scr.narrow)
  rw [tot]
  rcases adj with eq | eq <;> rw [eq]
  · exact (t.pair_weights crit scr.toCoupled scr.le charge.inside).original
  have rev : AnchorTriple F x z y := ⟨t.ac,t.ab,t.bc.symm⟩
  have floor := charge.inside
  simp only [side]
  rw [shore_swap F x y z] at floor ⊢
  rw [show cost F 4 x+cost F 4 y+cost F 4 z = cost F 4 x+cost F 4 z+cost F 4 y by ring]
  exact (rev.pair_weights crit scr.toCoupled scr.le floor).original

theorem link_set (h : GreedyTriangle F a b c) (crit : EdgeCritical G 5)
    (scr : Screened G F) (big : 2000000 ≤ (Fintype.card V : ℝ))
    (low : totalCost F 4 < 0.398*(Fintype.card V : ℝ)^2)
    {m₁ b₁ q₁ m₂ b₂ q₂ m₃ b₃ q₃ : ℕ}
    (u₁ : ShoreData G F a (shore F a b c) m₁ b₁ q₁)
    (u₂ : ShoreData G F b (shore F b c a) m₂ b₂ q₂)
    (u₃ : ShoreData G F c (shore F c a b) m₃ b₃ q₃) :
    LinkSet (graphData F a b c m₁ b₁ q₁ m₂ b₂ q₂ m₃ b₃ q₃)
      (extraCost F (common3 F a b c) (cost F 4 c)) := by
  have p := h.toAnchorTriple
  have hb : cost F 4 b ≤ Fintype.card V+2 := by
    linarith only [h.bc_cost,h.last_bound low,big]
  have ha := (h.first b).trans hb
  constructor <;> rw [data_left,add_sub_cancel_right]
  · exact private_limit h crit scr big p u₁ h.chargeA (Or.inl rfl) (Or.inl rfl) ha rfl
  · exact private_limit h crit scr big p.rotate u₂ h.chargeB (j := a) (Or.inr rfl) (Or.inl rfl)
      hb (S := cost F 4 a+cost F 4 b+cost F 4 c) (by ring)
  exact private_limit h crit scr big p.rotate.rotate u₃ h.chargeD (j := a) (Or.inl rfl)
    (Or.inr rfl) hb (S := cost F 4 a+cost F 4 b+cost F 4 c) (by ring)

end Erdos917.Accounts