import Erdos917.LinkProgram

/-!
# Integer forms for the demand from the third shore
-/

namespace Erdos917.Slots.Expanded
noncomputable section

def combinedSize (i j : ℕ) := sizeAt i + single j

def flowForm (i j q : ℕ) : Wide :=
  widen (sizeAt 2*(X 3+combinedSize i j+sizeAt j-X 0) + excess 2) +
    arcs 2 - widen (missing q)

def placeLine (i j k h : ℕ) : Lin :=
  (1000*(1+h)) • (combinedSize i j-2 • coverAt i) -
    (k*h) • (758 • X 0-1000 • (2 • costAt i+costAt j-X 1))

def capacityForm (i j k h : ℕ) : Wide :=
  let g := combinedSize i j
  widen (placeLine i j k h*placeLine i j k h) +
    (4000000*h) • (widen (excess i)+(2*k) • remainder i j + arcs i +
      widen (4 • (coverAt i*single j)+g*(costAt i-g)))

def placeForm (i j q k h : ℕ) : Wide :=
  capacityForm i j k h - (4000000*h) • (flowForm i j q + widen (missing 0))

def placeForms (i j q : ℕ) (ks : List (ℕ × ℕ)) : List Wide :=
  ks.flatMap fun (k,h) => twoBills (placeForm i j q k h) (4000000*h*(2*k+1))

end
end Erdos917.Slots.Expanded

namespace Erdos917.Accounts
open Slots Slots.Expanded

variable {t : Data} {x y z : Loss} {w L R : ℝ}

set_option maxHeartbeats 1500000 in
theorem ExtraView.place_form {i j q : ℕ} {s d : Side} {l : Loss} {p r f g Q H : ℝ}
    (a : ExtraView (t.expanded x y z) t i s l p r) (b : View t j d f g)
    (old : Reserved t x y z w) (cross : (Slots.missing q).eval t.values = Q)
    (bound : Placement t.n t.a.c t.sum s.c d.c t.d.c s.y d.y t.d.y
      (d.o-t.z) s.m s.D t.d.D H l.J z.J t.ab Q)
    (pay : H ≤ t.left-w) (k h : ℕ) :
    0 ≤ (placeForm i j q k h).eval (t.expanded x y z) +
      (↑(4000000*h*(2*k+1) : ℕ) : ℝ)*(t.left-w) := by
  have cap := bound.mono pay k h (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  simp only [placeForm,capacityForm,flowForm,placeLine,combinedSize,Form.eval_sub,Form.eval_add,
    Form.eval_scale,eval_widen,t.low,eval_product,a.remainder_eq b,a.J,a.extra,a.cover,
    a.cost,a.size,b.sing,b.cost,b.size,t.X3,t.X0,t.X1,old.first.out,old.third.size,
    old.third.extra,old.viewD.J,cross]
  push_cast
  linarith only [cap]

theorem ExtraView.place_forms {i j q : ℕ} {s d : Side} {l : Loss} {p r f g Q H : ℝ}
    (a : ExtraView (t.expanded x y z) t i s l p r) (b : View t j d f g)
    (old : Reserved t x y z w) (cross : (Slots.missing q).eval t.values = Q)
    (bound : Placement t.n t.a.c t.sum s.c d.c t.d.c s.y d.y t.d.y
      (d.o-t.z) s.m s.D t.d.D H l.J z.J t.ab Q)
    (pay : H ≤ t.left-w) (ks : List (ℕ × ℕ)) :
    ∀ e ∈ placeForms i j q ks, 0 ≤ e.eval (t.expanded x y z) := by
  intro e he
  obtain ⟨⟨k,h⟩,_,mem⟩ := List.mem_flatMap.mp he
  exact old.both_bills _ _ (a.place_form b old cross bound pay k h) e mem

end Erdos917.Accounts