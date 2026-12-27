import Erdos917.CombinedLoss
import Erdos917.WidePacket

/-!
# Coordinate bounds for all three shores

The greedy baseline absorbs half the square of the largest cost.
This provides a common cap for the arc variables even if all the
excess cost is concentrated on one shore.
-/

namespace Erdos917.Accounts
open Slots
noncomputable section

variable {t : Data} {x y z : Loss}

def additions (x y z : Loss) : List ℝ :=
  [x.J,y.J,z.J,x.f,y.f,z.f,x.g,y.g,z.g]

def Data.expanded (t : Data) (x y z : Loss) : Values :=
  ⟨t.values.x,fun i => if i < 7 then t.values.aux i else (additions x y z).getD (i-7) 0⟩

@[simp] theorem Data.low (t : Data) (x y z : Loss) : (t.expanded x y z).low = t.values := by
  unfold Values.low expanded
  congr 1
  funext i
  by_cases hi : i < 7
  · simp only [if_pos hi,values]
  simp only [if_neg hi,values,List.getD_eq_getElem?_getD,
    List.getElem?_eq_none (by simpa [auxiliary] using (Nat.le_of_not_gt hi) :
      t.auxiliary.length ≤ i),Option.getD_none]

theorem Sound.base_large (h : Sound t) : t.d.c*t.d.c ≤ 2*t.base := by
  unfold Data.base
  linarith only [sq_nonneg (2*t.a.c-t.d.c),sq_nonneg (2*t.b.c-t.d.c),
    mul_le_mul_of_nonneg_right h.dn h.d.positive.le,
    mul_nonneg (sub_nonneg.mpr h.bd) (h.z0.trans h.d.over)]

theorem WithLoss.in_box {s : Side} {l : Loss} {p q w : ℝ}
    (h : WithLoss s l t.n t.sum t.u p q w) (g : Good s t.n t.sum t.u t.z p q)
    (r : Sound t) (cap : s.c ≤ t.d.c) (ex : s.D+t.base ≤ t.C) :
    (0 ≤ l.J ∧ l.J ≤ t.n*t.n) ∧ (0 ≤ l.f ∧ l.f ≤ t.n*t.n) ∧
    (0 ≤ l.g ∧ l.g ≤ t.n*t.n) := by
  have cm : s.y ≤ s.c := by linarith only [g.fit,g.rank,g.lower]
  have mc : 2*s.m ≤ s.c := by linarith only [g.cover,g.rank,g.fit,cm]
  have cc := cap.trans r.dn
  have pos := g.nonneg.trans (g.cover.trans g.rank)
  have mul_bound (b : ℝ) (hb : b ≤ t.n) : t.u*b ≤ t.n*t.n :=
    (mul_le_mul_of_nonneg_left hb r.u0).trans
      (mul_le_mul_of_nonneg_right r.un (r.u0.trans r.un))
  refine ⟨⟨h.J0,?_⟩,⟨h.f0,h.f1.trans (mul_bound _ ?_)⟩,h.g0,h.g1.trans (mul_bound _ ?_)⟩
  · have sq := mul_self_le_mul_self g.positive.le cap
    linarith only [h.upper,r.base_large,sq,mul_le_mul_of_nonneg_right mc g.positive.le,ex,r.upper]
  · unfold Side.targets
    linarith only [pos,cm,cc]
  unfold Side.gap
  linarith only [pos,g.fit,cc]

theorem Combined.bounded_all (h : Combined t x y z) : (t.expanded x y z).WideBounded := by
  have hl := h.baseline
  unfold Data.left at hl
  have a := h.sideA.in_box h.a h.toSound (h.ab.trans h.bd)
    (by linarith only [hl,h.b.extra,h.d.extra])
  have b := h.sideB.in_box h.b h.toSound h.bd (by linarith only [hl,h.a.extra,h.d.extra])
  have d := h.sideD.in_box h.d h.toSound le_rfl (by linarith only [hl,h.a.extra,h.b.extra])
  have box : ∀ r ∈ additions x y z, 0 ≤ r ∧ r ≤ t.n*t.n := by
    simp only [additions,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    exact ⟨a.1,b.1,d.1,a.2.1,b.2.1,d.2.1,a.2.2,b.2.2,d.2.2⟩
  constructor
  · rw [Data.low]
    exact h.toSound.bounded
  intro i lo _
  simp only [Data.expanded,if_neg (not_lt.mpr lo)]
  exact get_range (mul_self_nonneg _) box _

end
end Erdos917.Accounts
