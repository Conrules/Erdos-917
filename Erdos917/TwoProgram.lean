import Erdos917.TwoPrice
import Erdos917.ChainTransfer

/-!
# Constraints for two sets of targets on each shore

The prices in the input are applied to the residual rectangles.
The proof for one shore does not use containment of the two sets.
-/

namespace Erdos917.Slots.Expanded
noncomputable section

def residualLine (i a b h : ℕ) : Lin :=
  a • radius i + (b*h) • (gap i - radius i + coverAt i) - (a*h) • X 4

def residualRect (i a b h : ℕ) : Wide :=
  if b = 0 then 0 else
  (4*a*h) •
    (b • (widen (excess i) + arcs i - widen (need i) +
      widen (radius i * (radius i - coverAt i)) - widen (radius i * gap i)) +
      a • lost i - b • lost i + (b*h) • service i) +
    widen (residualLine i a b h * residualLine i a b h)

def residuals (pr : Prices) (i : ℕ) : List Wide :=
  pr.rectangle.map (fun t => residualRect i t.1 t.2.1 t.2.2)

def paired (pr : Prices) (ks ps : List ℕ) : Rows where
  lines := (chains ⟨pr.degree,[]⟩ ks ps).lines
  bounds := (chains ⟨pr.degree,[]⟩ ks ps).bounds ++
    residuals pr 0 ++ residuals pr 1 ++ residuals pr 2

end
end Erdos917.Slots.Expanded

namespace Erdos917.Accounts
open SimpleGraph Slots Slots.Expanded

def RemainderPrice (s : Side) (l : Loss) (u p q : ℝ) : Prop :=
  ∀ A B : ℝ, 0 ≤ A → 0 ≤ B →
    0 ≤ 4*A*B*(s.D+l.J-s.demand u p q+s.targets*(s.targets-s.m)-s.targets*s.gap +
        (A-1)*l.f+B*l.g) + (A*s.targets+B*(s.gap-s.targets+s.m)-A*B*u)^2

structure PairedRows (t : Data) (x y z : Loss) : Prop where
  first : RemainderPrice t.a x t.u t.ab t.da
  second : RemainderPrice t.b y t.u t.bd t.ab
  third : RemainderPrice t.d z t.u t.da t.bd

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {a b c : V}

theorem paired_of_shores (h : AnchorTriple F a b c) (crit : EdgeCritical G 5)
    (nar : Narrow G F) (le : F ≤ G)
    {m₁ b₁ q₁ m₂ b₂ q₂ m₃ b₃ q₃ : ℕ}
    (u₁ : ShoreData G F a (shore F a b c) m₁ b₁ q₁)
    (u₂ : ShoreData G F b (shore F b c a) m₂ b₂ q₂)
    (u₃ : ShoreData G F c (shore F c a b) m₃ b₃ q₃) :
    PairedRows (graphData F a b c m₁ b₁ q₁ m₂ b₂ q₂ m₃ b₃ q₃)
      (losses G F a b c m₁ q₁) (losses G F b c a m₂ q₂) (losses G F c a b m₃ q₃) := by
  constructor
  · exact two_rectangle u₁ h crit nar le
  · simp only [graphData]
    rw [← common3_rotate F a b c]
    exact two_rectangle u₂ h.rotate crit nar le
  simp only [graphData]
  rw [← common3_rotate F a b c,← common3_rotate F b c a]
  exact two_rectangle u₃ h.rotate.rotate crit nar le

variable {v : Values} {t : Data} {i : ℕ} {s : Side} {l : Loss} {p q : ℝ}
    {x y z : Loss} {w : ℝ}

set_option maxHeartbeats 800000 in
theorem ExtraView.residual (a : ExtraView v t i s l p q)
    (h : RemainderPrice s l t.u p q) (k b m : ℕ) :
    0 ≤ (residualRect i k b m).eval v := by
  unfold residualRect
  split
  · exact le_rfl
  next nz =>
    have pos : 0 < (b : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero nz
    have u := h ((k : ℝ)/b) m (by positivity) (Nat.cast_nonneg _)
    field_simp at u
    simp only [residualLine,Form.eval_add,Form.eval_sub,Form.eval_scale,eval_widen,
      a.low,eval_product,a.J,a.f,a.g,a.cover,a.margin,a.rad,a.dem,a.extra,t.X4]
    push_cast
    linarith only [u]

theorem ExtraView.residual_rows (a : ExtraView v t i s l p q)
    (h : RemainderPrice s l t.u p q) (pr : Prices) :
    ∀ r ∈ residuals pr i, 0 ≤ r.eval v := by
  intro r hr
  obtain ⟨⟨k,b,u⟩,_,rfl⟩ := List.mem_map.mp hr
  exact a.residual h k b u

theorem Reserved.paired_valid (h : Reserved t x y z w) (j : JointBound t z)
    (f : Fan t x y w) (c : ChainPayment t w) (le : w ≤ t.left) (a : PairedRows t x y z)
    (pr : Prices) (ks ps : List ℕ) :
    (paired pr ks ps).Valid (t.expanded x y z) := by
  have old := h.chains_valid j f c le ⟨pr.degree,[]⟩ ks ps
  refine ⟨old.1,?_⟩
  simp only [paired,List.forall_mem_append]
  exact ⟨⟨⟨old.2,h.viewA.residual_rows a.first pr⟩,h.viewB.residual_rows a.second pr⟩,
    h.viewD.residual_rows a.third pr⟩

end Erdos917.Accounts
