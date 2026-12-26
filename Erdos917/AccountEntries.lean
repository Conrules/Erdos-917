import Erdos917.BoundedAccounts

/-!
# Identification of the entries in each block of the program

In particular, the third single-anchor count is computed by the
program rather than supplied directly. It agrees with the required
overlap by the identity for the sum of the three overlaps.
-/

namespace Erdos917.Accounts
open Slots

structure View (t : Data) (i : ℕ) (s : Side) (next prev : ℝ) : Prop where
  cost : (costAt i).eval t.values = s.c
  sing : (single i).eval t.values = s.o-t.z
  over : (overlapAt i).eval t.values = s.o
  size : (sizeAt i).eval t.values = s.y
  cover : (coverAt i).eval t.values = s.m
  rank : (rankAt i).eval t.values = s.b
  off : (inactive i).eval t.values = s.q
  extra : (excess i).eval t.values = s.D
  out : (Slots.missing i).eval t.values = next
  back : (Slots.missing ((i+2)%3)).eval t.values = prev

variable {t : Data} {i j : ℕ} {s r : Side} {p q w z : ℝ}

theorem Data.X0 (t : Data) : (X 0).eval t.values = t.n := rfl
theorem Data.X1 (t : Data) : (X 1).eval t.values = t.a.c := rfl
theorem Data.X2 (t : Data) : (X 2).eval t.values = t.b.c := rfl
theorem Data.X3 (t : Data) : (X 3).eval t.values = t.d.c := rfl
theorem Data.X4 (t : Data) : (X 4).eval t.values = t.u := rfl
theorem Data.X5 (t : Data) : (X 5).eval t.values = t.z := rfl
theorem Data.total (t : Data) : sumCosts.eval t.values = t.sum := rfl
theorem Data.weight (t : Data) : Slots.weight.eval t.values = t.sum+t.u-t.n := rfl

theorem make_view (good : Good s t.n t.sum t.u t.z p q)
    (hc : (costAt i).eval t.values = s.c)
    (hs : (single i).eval t.values = s.o-t.z)
    (hm : (coverAt i).eval t.values = s.m)
    (hb : (rankAt i).eval t.values = s.b)
    (hr : (inactive i).eval t.values = s.q)
    (hd : (excess i).eval t.values = s.D)
    (hn : (Slots.missing i).eval t.values = p)
    (hp : (Slots.missing ((i+2)%3)).eval t.values = q) :
    View t i s p q := by
  have ho : (overlapAt i).eval t.values = s.o := by
    rw [overlapAt,Form.eval_add,hs,t.X5,sub_add_cancel]
  refine ⟨hc,hs,ho,?_,hm,hb,hr,hd,hn,hp⟩
  rw [sizeAt,Form.eval_add,Form.eval_sub,hc,t.weight,ho,← good.count]

theorem Sound.first (h : Sound t) : View t 0 t.a t.ab t.da :=
  make_view h.a rfl rfl rfl rfl rfl rfl rfl rfl

theorem Sound.second (h : Sound t) : View t 1 t.b t.bd t.ab :=
  make_view h.b rfl rfl rfl rfl rfl rfl rfl rfl

theorem Sound.third (h : Sound t) : View t 2 t.d t.da t.bd := by
  refine make_view h.d rfl ?_ rfl rfl rfl rfl rfl rfl
  change t.sum+t.u-t.n-(2:ℕ)*t.z-(t.a.o-t.z)-(t.b.o-t.z) = t.d.o-t.z
  push_cast
  linarith only [h.overlap]

theorem View.lines (v : View t i s p q) (h : Good s t.n t.sum t.u t.z p q) :
    ∀ a ∈ localLines i, 0 ≤ a.eval t.values := by
  simp only [localLines,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,
    and_true,Form.eval_sub,Form.eval_add,Form.eval_scale,v.sing,v.cover,v.rank,v.off,
    v.size,v.cost]
  push_cast
  exact ⟨sub_nonneg.mpr h.over,h.nonneg,sub_nonneg.mpr h.cover,sub_nonneg.mpr h.rank,
    by linarith only [h.fit],sub_nonneg.mpr h.lower⟩

theorem View.bounds (v : View t i s p q) (a : View t j r w z)
    (h : Good s t.n t.sum t.u t.z p q) (cross : Cross s r t.n p) :
    ∀ b ∈ localBounds i j, 0 ≤ b.eval t.values := by
  simp only [localBounds,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,
    and_true,Form.eval_sub,eval_product,v.extra,v.out,v.rank,a.rank,v.cover,a.cover,
    v.off,a.off]
  exact ⟨h.extra,by linarith only [cross.forward],by linarith only [cross.reverse]⟩

theorem View.ratio (v : View t i s p q) (h : Good s t.n t.sum t.u t.z p q)
    (k l : ℕ) (hk : 0 < k) (kl : 3*k < 2*l)
    (test : 0 ≤ (Slots.threshold i k l).eval t.values) :
    0 ≤ (due i k l).eval t.values := by
  have edge : (edgeMargin i).eval t.values = s.margin t.n t.sum := by
    simp only [edgeMargin,Form.eval_sub,Form.eval_scale,t.X0,t.total,v.over,v.cost,Side.margin]
    push_cast
    rfl
  have dem : (need i).eval t.values = s.demand t.u p q := by
    simp only [need,Form.eval_sub,Form.eval_add,eval_product,v.size,v.cost,v.out,v.back,
      v.off,v.cover,t.X4,Side.demand]
  simp only [Slots.threshold,Form.eval_sub,Form.eval_add,Form.eval_scale,edge,v.cost] at test
  push_cast at test
  rw [due,Form.eval_sub,Form.eval_scale,Form.eval_scale,v.extra,dem]
  exact h.rule k l (by exact_mod_cast hk) (by exact_mod_cast kl) test

theorem Sound.payable (h : Sound t) : Payable t.values := by
  intro i hi
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
  · exact h.first.ratio h.a
  · exact h.second.ratio h.b
  exact h.third.ratio h.d

end Erdos917.Accounts
