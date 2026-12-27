import Erdos917.CentralBounds

/-!
# Charging private links, placements and capped flows to one exterior amount
-/

namespace Erdos917.Accounts
open SimpleGraph Slots Slots.Expanded
open scoped Classical

variable {τ : ℕ} {t : Data} {x y z : Loss} {w L R : ℝ}

theorem ExtraView.central_private_forms {i j b : ℕ} {s d t' : Side} {l : Loss} {p q f g u v : ℝ}
    (a : ExtraView (t.expanded x y z) t i s l p q) (c : View t j d f g) (h : View t b t' u v)
    (old : CentralBudget t x y z w) (bound : s.privateLimit t.n t.sum t.a.c t'.c d.c t.C (t.left-w))
    {ks : List ℕ} (small : ∀ k ∈ ks, k ≤ 64) :
    ∀ r ∈ privateForms i j b ks, 0 ≤ r.eval (t.expanded x y z) := by
  intro r hr
  obtain ⟨k,hk,mem⟩ := List.mem_flatMap.mp hr
  exact old.both_bills _ _ (a.private_form c h bound k (small k hk)) r mem

set_option maxHeartbeats 1500000 in
theorem ExtraView.central_place_form {i j q : ℕ} {s d : Side} {l : Loss} {p r f g Q H : ℝ}
    (a : ExtraView (t.expanded x y z) t i s l p r) (b : View t j d f g)
    (old : CentralBudget t x y z w) (cross : (Slots.missing q).eval t.values = Q)
    (bound : RatePlacement τ t.n t.a.c t.sum s.c d.c t.d.c s.y d.y t.d.y
      (d.o-t.z) s.m s.D t.d.D H l.J z.J t.ab Q)
    (pay : H ≤ t.left-w) (k h : ℕ) :
    0 ≤ (ratePlaceForm τ i j q k h).eval (t.expanded x y z) +
      (↑(4000000*h*(2*k+1) : ℕ) : ℝ)*(t.left-w) := by
  have cap := bound.mono pay k h (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  simp only [ratePlaceForm,rateCapacityForm,flowForm,ratePlaceLine,combinedSize,Form.eval_sub,Form.eval_add,
    Form.eval_scale,eval_widen,t.low,eval_product,a.remainder_eq b,a.J,a.extra,a.cover,
    a.cost,a.size,b.sing,b.cost,b.size,t.X3,t.X0,t.X1,old.first.out,old.third.size,
    old.third.extra,old.viewD.J,cross]
  push_cast
  linarith only [cap]

theorem ExtraView.central_place_forms {i j q : ℕ} {s d : Side} {l : Loss} {p r f g Q H : ℝ}
    (a : ExtraView (t.expanded x y z) t i s l p r) (b : View t j d f g)
    (old : CentralBudget t x y z w) (cross : (Slots.missing q).eval t.values = Q)
    (bound : RatePlacement τ t.n t.a.c t.sum s.c d.c t.d.c s.y d.y t.d.y
      (d.o-t.z) s.m s.D t.d.D H l.J z.J t.ab Q)
    (pay : H ≤ t.left-w) (ks : List (ℕ × ℕ)) :
    ∀ e ∈ ratePlaceForms τ i j q ks, 0 ≤ e.eval (t.expanded x y z) := by
  intro e he
  obtain ⟨⟨k,h⟩,_,mem⟩ := List.mem_flatMap.mp he
  exact old.both_bills _ _ (a.central_place_form b old cross bound pay k h) e mem

set_option maxHeartbeats 1500000 in
theorem ExtraView.central_capped_row {i j : ℕ} {s d : Side} {l : Loss} {p r f g H M P : ℝ}
    (a : ExtraView (t.expanded x y z) t i s l p r) (b : View t j d f g)
    (old : CentralBudget t x y z w) (cross : M+P = t.da+t.bd)
    (bound : RateLocalFlow τ t.n t.a.c s.c d.c t.d.c s.y d.y t.d.y
      (d.o-t.z) s.D t.d.D H z.J M P)
    (pay : H ≤ t.left-w) (k h : ℕ) :
    0 ≤ (rateCappedRow τ i j k h).eval (t.expanded x y z) +
      (↑(4000000*h*(2*k+1) : ℕ) : ℝ)*(t.left-w) := by
  have cap := bound.mono pay k h (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  rw [sub_sub _ M P,cross] at cap
  simp only [rateCappedRow,flowForm,rateCapLine,combinedSize,Form.eval_sub,Form.eval_add,
    Form.eval_scale,eval_widen,t.low,eval_product,a.extra,a.cost,a.size,b.sing,b.cost,b.size,
    t.X3,t.X0,t.X1,old.second.out,old.third.out,old.third.size,old.third.extra,old.viewD.J]
  push_cast
  linarith only [cap]

theorem ExtraView.central_capped_rows {i j : ℕ} {s d : Side} {l : Loss} {p r f g H M P : ℝ}
    (a : ExtraView (t.expanded x y z) t i s l p r) (b : View t j d f g)
    (old : CentralBudget t x y z w) (cross : M+P = t.da+t.bd)
    (bound : RateLocalFlow τ t.n t.a.c s.c d.c t.d.c s.y d.y t.d.y
      (d.o-t.z) s.D t.d.D H z.J M P)
    (pay : H ≤ t.left-w) (ks : List (ℕ × ℕ)) :
    ∀ e ∈ rateCappedRows τ i j ks, 0 ≤ e.eval (t.expanded x y z) := by
  intro e he
  obtain ⟨⟨k,h⟩,_,mem⟩ := List.mem_flatMap.mp he
  exact old.both_bills _ _ (a.central_capped_row b old cross bound pay k h) e mem

end Erdos917.Accounts
