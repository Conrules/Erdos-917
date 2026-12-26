import Erdos917.Cases3850Part01
import Erdos917.Cases3850Part02
import Erdos917.Cases3850Part03
import Erdos917.Cases3850Part04
import Erdos917.Cases3850Part05
import Erdos917.Cases3850Part06
import Erdos917.Cases3850Part07
import Erdos917.Cases3850Part08

/-! The two children of each split exhaust all real assignments. Combining the checked leaves therefore gives an unconditional implication from the stated rows and cost rules. -/

namespace Erdos917.Slots.Certificate3850

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

theorem result : Proves markedRows 3850 :=
  (split_at (Cut.ratio 0 3000 10000)
    (split_at (Cut.ratio 1 2500 10000)
    (split_at (Cut.ratio 2 2000 10000) part01 part02)
    (split_at (Cut.ratio 1 2000 10000) part03 part04))
    (split_at (Cut.ratio 0 2000 10000)
    (split_at (Cut.ratio 1 2000 10000)
    (split_at (Cut.ratio 2 1500 10000) part05 part06) part07) part08))
end Erdos917.Slots.Certificate3850
