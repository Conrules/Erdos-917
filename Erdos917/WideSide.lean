import Erdos917.WideProgram
import Erdos917.WideAccounts

/-!
# Interpreting the enlarged rows on one shore
-/

namespace Erdos917.Accounts
open Slots Slots.Expanded

structure ExtraView (v : Values) (t : Data) (i : ℕ) (s : Side) (l : Loss) (p q : ℝ) : Prop
    extends View t i s p q where
  low : v.low = t.values
  J : (Expanded.arcs i).eval v = l.J
  f : (lost i).eval v = l.f
  g : (Expanded.service i).eval v = l.g

variable {v : Values} {t : Data} {i j : ℕ} {s : Side} {l : Loss} {p q w : ℝ}

namespace ExtraView

theorem price (a : ExtraView v t i s l p q)
    (h : WithLoss s l t.n t.sum t.u p q w) (b : Good s t.n t.sum t.u t.z p q)
    (k m : ℕ) (hk : 0 < k) (km : 3*k < 2*m)
    (test : 0 ≤ (Slots.threshold i k m).eval v.low) :
    0 ≤ (Expanded.due i k m).eval v := by
  have edge : (edgeMargin i).eval t.values = s.margin t.n t.sum := by
    simp only [edgeMargin,Form.eval_sub,Form.eval_scale,t.X0,t.total,a.over,a.cost,Side.margin]
    push_cast
    rfl
  simp only [a.low,Slots.threshold,Form.eval_sub,Form.eval_add,Form.eval_scale,edge,a.cost] at test
  push_cast at test
  simp only [Expanded.due,Form.eval_sub,Form.eval_scale,Form.eval_add,eval_widen,a.low,a.extra,
    show (aux16 (7+i)).eval v = l.J from a.J]
  exact h.pay b.positive b.extra k m (by exact_mod_cast hk) (by exact_mod_cast km) test

theorem dem (a : ExtraView v t i s l p q) :
    (need i).eval t.values = s.demand t.u p q := by
  simp only [need,Form.eval_sub,Form.eval_add,eval_product,a.size,a.cost,a.out,a.back,
    a.off,a.cover,t.X4,Side.demand]

theorem rad (a : ExtraView v t i s l p q) :
    (radius i).eval t.values = s.targets := by
  simp only [radius,Form.eval_sub,a.size,a.off,Side.targets]

theorem margin (a : ExtraView v t i s l p q) :
    (Expanded.gap i).eval t.values = s.gap := by
  simp only [Expanded.gap,Form.eval_sub,a.cost,a.size,Side.gap]

theorem support (a : ExtraView v t i s l p q) :
    (Expanded.outer i).eval t.values = s.m+s.gap := by
  simp only [Expanded.outer,Form.eval_add,a.cover,a.margin]

theorem basic_rows (a : ExtraView v t i s l p q)
    (h : WithLoss s l t.n t.sum t.u p q w) : ∀ r ∈ basic i, 0 ≤ r.eval v := by
  simp only [basic,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true,
    Form.eval_add,Form.eval_sub,eval_widen,a.low,eval_product,a.J,a.f,a.g,a.cover,a.margin,
    a.rad,a.cost,a.dem,a.extra,t.X4]
  exact ⟨h.J0,h.f0,h.g0,sub_nonneg.mpr h.f1,sub_nonneg.mpr h.g1,sub_nonneg.mpr h.upper,
    by linarith only [h.lower]⟩

theorem degree_rows (a : ExtraView v t i s l p q)
    (h : WithLoss s l t.n t.sum t.u p q w) (m : (markedGap i j).eval t.values = w) (r : ℕ) :
    0 ≤ (observer i r).eval v ∧ 0 ≤ (matching i j r).eval v := by
  simp only [observer,matching,Form.eval_add,Form.eval_sub,Form.eval_scale,eval_widen,
    a.low,eval_product,a.J,a.cover,a.support,a.margin,a.extra,m]
  push_cast
  constructor
  · linarith only [h.privateBound r (Nat.cast_nonneg _)]
  linarith only [h.matchingBound r (Nat.cast_nonneg _)]

set_option maxHeartbeats 800000 in
theorem rect (a : ExtraView v t i s l p q)
    (h : WithLoss s l t.n t.sum t.u p q w) (k b m : ℕ) :
    0 ≤ (rectangle i k b m).eval v := by
  unfold rectangle
  split
  · exact le_rfl
  next nz =>
    have pos : 0 < (b : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero nz
    have u := h.rectangle ((k : ℝ)/b) m (by positivity) (Nat.cast_nonneg _)
    field_simp at u
    simp only [rectLine,Form.eval_add,Form.eval_sub,Form.eval_scale,eval_widen,
      a.low,eval_product,a.J,a.f,a.g,a.cover,a.margin,a.rad,a.dem,a.extra,t.X4]
    push_cast
    linarith only [u]

theorem rows (a : ExtraView v t i s l p q)
    (h : WithLoss s l t.n t.sum t.u p q w) (m : (markedGap i j).eval t.values = w)
    (prices : Prices) : ∀ r ∈ sideRows prices i j, 0 ≤ r.eval v := by
  simp only [sideRows,List.forall_mem_append]
  refine ⟨⟨a.basic_rows h,?_⟩,?_⟩
  · intro r hr
    obtain ⟨k,_,hk⟩ := List.mem_flatMap.mp hr
    rcases List.mem_cons.mp hk with rfl | h'
    · exact (a.degree_rows h m k).1
    rw [List.mem_singleton.mp h']
    exact (a.degree_rows h m k).2
  intro r hr
  obtain ⟨⟨k,b,u⟩,_,rfl⟩ := List.mem_map.mp hr
  exact a.rect h k b u

end ExtraView
end Erdos917.Accounts
