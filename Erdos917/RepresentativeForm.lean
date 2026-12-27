import Erdos917.RepresentativePair
import Erdos917.CentralBase

/-!
# The integral quadratic form of a representative estimate
-/

namespace Erdos917.Slots.Expanded
noncomputable section

def representativeGap (i : ℕ) : Wide :=
  let h := sizeAt i-coverAt i
  widen (h*(h-coverAt i))-(extraPairs i+widen (radius i*(radius i-coverAt i)))

def representativeForm (i j m a b : ℕ) : Wide :=
  let h := sizeAt i-coverAt i
  let row := (a+b) • h - 8 • (rankAt j-coverAt j)
  (4*b) • (16 • widen (missing m)-a • representativeGap i)+widen (row*row)

def representativeRows (i j m : ℕ) (ks : List (ℕ × ℕ)) : List Wide :=
  ks.map fun (a,b) => representativeForm i j m a b

end
end Erdos917.Slots.Expanded

namespace Erdos917.Accounts
open SimpleGraph Slots Slots.Expanded
open scoped Classical

variable {τ : ℕ} {t : Data} {x y z : Loss} {w L R : ℝ}

variable {i j m : ℕ} {s d : Side} {l : Loss} {p q f g M : ℝ}

theorem ExtraView.rep_gap (a : ExtraView (t.expanded x y z) t i s l p q) :
    (representativeGap i).eval (t.expanded x y z) =
      (s.y-s.m)*(s.y-s.m-s.m)-s.available l t.u p q := by
  simp only [representativeGap,Form.eval_sub,Form.eval_add,eval_widen,t.low,eval_product,
    a.size,a.cover,a.extra_pairs,a.rad,Side.available]
  ring

set_option maxHeartbeats 900000 in
theorem ExtraView.representative_rows
    (a : ExtraView (t.expanded x y z) t i s l p q) (b : View t j d f g)
    (cross : (Slots.missing m).eval t.values = M)
    (bound : Represented s l t.u p q M (d.b-d.m)) (ks : List (ℕ × ℕ)) :
    ∀ e ∈ representativeRows i j m ks, 0 ≤ e.eval (t.expanded x y z) := by
  intro e he
  obtain ⟨⟨k,h⟩,_,rfl⟩ := List.mem_map.mp he
  have pay := bound (k/8) (h/8) (by positivity) (by positivity)
  simp only [representativeForm,Form.eval_add,Form.eval_sub,Form.eval_scale,eval_widen,t.low,
    a.rep_gap,eval_product,cross,a.size,a.cover,b.rank,b.cover]
  push_cast
  linarith only [pay]

end Erdos917.Accounts
