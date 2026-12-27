import Erdos917.Cases758Part01
import Erdos917.Cases758Part02
import Erdos917.Cases758Part03
import Erdos917.Cases758Part04
import Erdos917.Cases758Part05
import Erdos917.Cases758Part06
import Erdos917.Cases758Part07
import Erdos917.Cases758Part08
import Erdos917.Cases758Part09
import Erdos917.Cases758Part10
import Erdos917.Cases758Part11
import Erdos917.Cases758Part12
import Erdos917.Cases758Part13
import Erdos917.Cases758Part14
import Erdos917.Cases758Part15
import Erdos917.Cases758Part16

/-! Each linear test covers both of its closed half-spaces. The complete tree joins all 218 leaves. -/

namespace Erdos917.Slots.Certificate758

set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

theorem result : Proves systemRows 3950 :=
  (split_at (Cut.plane [918,-1000,0,0,2000,0,4000,-2000,-1000,-1000,-1000,6000,-5000,-5000,3000,-6000,-6000])
    (split_at (Cut.plane [-2016,-2000,0,0,1000,-1000,3000,-1000,-4000,-1000,-1000,6000,-3000,-3000,5000,-3000,-3000])
      part1
      (split_at (Cut.plane [-2503,-1000,0,0,-1000,0,-1000,0,-4000,0,0,4000,2000,2000,4000,6000,6000])
        part2
        (split_at (Cut.plane [-2165,-1000,0,0,-4000,-2000,3000,-2000,0,-1000,-1000,6000,-3000,-1000,6000,-1000])
          part3
          (split_at (Cut.plane [-650,-2000,0,0,-2000,-2000,3000,0,-1000,-1000,-1000,5000,1000,-6000,3000,1000,-5000])
            part4
            part5))))
    (split_at (Cut.plane [740,0,0,0,0,0,0,2000,0,-1000,1000,0,5000,-6000,-1000,3000,-4000])
      (split_at (Cut.plane [-601,0,0,0,1000,0,-2000,3000,-1000,-1000,0,-6000,5000,-3000,-5000,3000,-3000])
        part6
        (split_at (Cut.plane [-745,0,0,0,0,0,-2000,2000,0,-1000,0,-5000,6000,0,-2000,3000,1000])
          (split_at (Cut.plane [-2531,0,0,0,-1000,0,0,1000,0,-3000,1000,1000,6000,-3000,4000,4000,1000])
            part7
            (split_at (Cut.plane [2173,-1000,-1000,0,3000,0,2000,2000,-1000,0,0,1000,0,-6000,-2000,-2000,-5000])
              part8
              part9))
          (split_at (Cut.plane [-2007,0,0,0,-1000,0,1000,-1000,-2000,0,1000,6000,-1000,-1000,3000,1000,2000])
            part10
            (split_at (Cut.plane [3736,-1000,-1000,0,6000,1000,1000,2000,-3000,-2000,0,-2000,0,-6000,-5000,-4000,-5000])
              part11
              part12))))
      (split_at (Cut.plane [-917,0,0,1000,-1000,0,2000,0,0,0,0,6000,2000,-3000,5000,3000,-1000])
        (split_at (Cut.plane [1883,0,0,0,0,0,2000,0,-1000,-1000,2000,4000,1000,-6000,1000,-2000,-4000])
          (split_at (Cut.plane [-2095,0,0,0,-1000,0,2000,0,-1000,1000,-1000,6000,1000,-2000,4000,3000])
            part13
            part14)
          part15)
        part16)))

end Erdos917.Slots.Certificate758
