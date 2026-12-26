import Erdos917.Cases3900Part01
import Erdos917.Cases3900Part02
import Erdos917.Cases3900Part03
import Erdos917.Cases3900Part04
import Erdos917.Cases3900Part05
import Erdos917.Cases3900Part06
import Erdos917.Cases3900Part07
import Erdos917.Cases3900Part08
import Erdos917.Cases3900Part09
import Erdos917.Cases3900Part10
import Erdos917.Cases3900Part11
import Erdos917.Cases3900Part12
import Erdos917.Cases3900Part13
import Erdos917.Cases3900Part14
import Erdos917.Cases3900Part15
import Erdos917.Cases3900Part16
import Erdos917.Cases3900Part17
import Erdos917.Cases3900Part18
import Erdos917.Cases3900Part19
import Erdos917.Cases3900Part20
import Erdos917.Cases3900Part21
import Erdos917.Cases3900Part22
import Erdos917.Cases3900Part23
import Erdos917.Cases3900Part24
import Erdos917.Cases3900Part25
import Erdos917.Cases3900Part26
import Erdos917.Cases3900Part27
import Erdos917.Cases3900Part28
import Erdos917.Cases3900Part29
import Erdos917.Cases3900Part30
import Erdos917.Cases3900Part31

/-! The two children of each split exhaust all real assignments. Combining the checked leaves therefore gives an unconditional implication from the stated rows and cost rules. -/

namespace Erdos917.Slots.Certificate3900

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

theorem result : Proves contactRows 3900 :=
  (split_at (Cut.plane [3691,0,0,-6000,-3000,0,-6000,-6000,0,1000,1000,0,1000,5000,1000,2000,6000])
    (split_at (Cut.plane [-51,0,-1000,0,1000,0,-2000,4000,-1000,0,0,-5000,6000,-3000,-6000,4000,-4000])
    (split_at (Cut.plane [1938,-1000,-4000,-2000,-2000,-6000,1000,2000,0,-1000,-1000,0,2000,-1000,0,2000,-1000])
    (split_at (Cut.ratio 1 1000 10000)
    (split_at (Cut.ratio 1 1600 10000) part01 part02) part03)
    (split_at (Cut.plane [2177,-1000,-3000,-2000,-2000,-6000,1000,2000,0,-1000,0,0,1000,0,0,1000,0])
    (split_at (Cut.ratio 1 1500 10000) part04 part05) part06))
    (split_at (Cut.ratio 0 1500 10000)
    (split_at (Cut.plane [1295,0,-1000,1000,1000,0,3000,0,0,0,1000,5000,-2000,-6000,3000,-3000,-6000])
    (split_at (Cut.ratio 0 2000 10000)
    (split_at (Cut.plane [1012,0,0,1000,1000,0,-1000,3000,0,0,1000,-6000,2000,1000,-5000,1000,1000])
    (split_at (Cut.plane [-912,0,0,3000,2000,0,1000,3000,0,0,4000,-5000,-2000,4000,-6000,-4000,4000])
    (split_at (Cut.plane [-255,-1000,-1000,4000,2000,0,1000,6000,-1000,0,1000,-5000,3000,-4000,-5000,1000,-4000])
    (split_at (Cut.plane [1109,0,-1000,-1000,-1000,0,2000,-3000,0,0,-1000,6000,-2000,-3000,4000,-1000,-2000]) part07 part08) part09) part10) part11)
    (split_at (Cut.plane [1792,0,0,1000,1000,0,-2000,3000,0,0,1000,-6000,2000,2000,-5000,2000,2000])
    (split_at (Cut.plane [550,0,0,1000,1000,1000,-2000,2000,1000,0,2000,-6000,4000,3000,-4000,2000,3000])
    (split_at (Cut.plane [790,-1000,-1000,3000,4000,1000,1000,4000,-1000,0,1000,-5000,-1000,-1000,-6000,-3000,-4000]) part12 part13) part14) part15))
    (split_at (Cut.plane [2973,-1000,-1000,4000,3000,0,4000,4000,0,0,2000,-2000,-2000,-6000,-4000,-5000,-6000]) part16
    (split_at (Cut.plane [940,0,-1000,1000,0,0,1000,2000,0,-1000,1000,2000,4000,-6000,1000,2000,-3000])
    (split_at (Cut.ratio 0 2000 10000) part17 part18) part19))) part20))
    (split_at (Cut.plane [6,0,0,0,0,0,-4000,2000,-1000,1000,0,-6000,6000,0,-6000,6000,0])
    (split_at (Cut.plane [4741,-2000,-1000,-6000,-3000,0,-6000,-6000,0,0,0,0,4000,0,0,4000,0]) part21
    (split_at (Cut.plane [5411,-1000,-1000,-6000,-2000,0,-5000,-6000,0,-1000,0,1000,1000,0,1000,1000,0]) part22 part23))
    (split_at (Cut.plane [4414,-1000,-2000,-6000,-2000,0,-6000,-6000,-1000,0,0,4000,0,0,4000,0,0]) part24
    (split_at (Cut.plane [5135,-1000,-1000,-6000,-2000,0,-5000,-5000,0,0,0,1000,1000,0,1000,1000,0])
    (split_at (Cut.plane [2153,-2000,-3000,-1000,-3000,-6000,1000,1000,0,-1000,0,2000,0,0,2000,0,0])
    (split_at (Cut.ratio 0 1500 10000)
    (split_at (Cut.plane [2140,0,-1000,-2000,-4000,0,-5000,-1000,-2000,0,-6000,-2000,5000,-6000,1000,6000,-6000]) part25
    (split_at (Cut.plane [554,-1000,1000,-1000,0,0,2000,-4000,0,0,-4000,6000,-5000,-4000,3000,-2000,-3000])
    (split_at (Cut.plane [2508,-1000,-3000,0,-3000,0,-5000,1000,-4000,0,-6000,-2000,6000,-6000,1000,3000,-2000]) part26 part27) part28)) part29) part30) part31))))
end Erdos917.Slots.Certificate3900
