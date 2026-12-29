import Erdos917.Cases778Total

/-!
# A triangle cost gap of 0.776

A cheapest triangle supplies the inequalities for the first certificate.
The extra 0.002 in its auxiliary price covers the common-neighbor allowance.
-/

namespace Erdos917
open SimpleGraph Accounts Slots

theorem triangleRate_776 {V : Type*} [Fintype V] {G F : SimpleGraph V}
    (crit : EdgeCritical G 5) (scr : Screened G F)
    (low : totalCost F 4 < 0.3958*(Fintype.card V : ℝ)^2) :
    TriangleRate F 776 :=
  center_criterion (σ := 0.002) (k := 778) (m := 3958) crit scr low
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide) Certificate778.result

end Erdos917
