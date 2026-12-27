import Erdos917.Cases3940Part01
import Erdos917.Cases3940Part02
import Erdos917.Cases3940Part03
import Erdos917.Cases3940Part04
import Erdos917.Cases3940Part05
import Erdos917.Cases3940Part06
import Erdos917.Cases3940Part07
import Erdos917.Cases3940Part08
import Erdos917.Cases3940Part09
import Erdos917.Cases3940Part10
import Erdos917.Cases3940Part11
import Erdos917.Cases3940Part12
import Erdos917.Cases3940Part13
import Erdos917.Cases3940Part14
import Erdos917.Cases3940Part15
import Erdos917.Cases3940Part16
import Erdos917.Cases3940Part17
import Erdos917.Cases3940Part18
import Erdos917.Cases3940Part19
import Erdos917.Cases3940Part20
import Erdos917.Cases3940Part21
import Erdos917.Cases3940Part22
import Erdos917.Cases3940Part23
import Erdos917.Cases3940Part24
import Erdos917.Cases3940Part25
import Erdos917.Cases3940Part26
import Erdos917.Cases3940Part27
import Erdos917.Cases3940Part28
import Erdos917.Cases3940Part29
import Erdos917.Cases3940Part30
import Erdos917.Cases3940Part31
import Erdos917.Cases3940Part32
import Erdos917.Cases3940Part33
import Erdos917.Cases3940Part34
import Erdos917.Cases3940Part35
import Erdos917.Cases3940Part36
import Erdos917.Cases3940Part37
import Erdos917.Cases3940Part38
import Erdos917.Cases3940Part39
import Erdos917.Cases3940Part40
import Erdos917.Cases3940Part41
import Erdos917.Cases3940Part42
import Erdos917.Cases3940Part43
import Erdos917.Cases3940Part44
import Erdos917.Cases3940Part45
import Erdos917.Cases3940Part46
import Erdos917.Cases3940Part47
import Erdos917.Cases3940Part48
import Erdos917.Cases3940Part49
import Erdos917.Cases3940Part50
import Erdos917.Cases3940Part51
import Erdos917.Cases3940Part52
import Erdos917.Cases3940Part53
import Erdos917.Cases3940Part54
import Erdos917.Cases3940Part55
import Erdos917.Cases3940Part56
import Erdos917.Cases3940Part57
import Erdos917.Cases3940Part58
import Erdos917.Cases3940Part59
import Erdos917.Cases3940Part60
import Erdos917.Cases3940Part61
import Erdos917.Cases3940Part62
import Erdos917.Cases3940Part63

/-! Each linear test covers both of its closed half-spaces. The complete tree joins all 1198 leaves. -/

namespace Erdos917.Slots.Certificate3940

set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

theorem result : Expanded.Proves systemRows 3940 :=
  (Expanded.split_at (Cut.plane [-7187,3000,4000,12000,5000,6000,9000,7000,1000,1000,3000,-1000,-2000,-6000,-4000,-4000,-6000])
    (Expanded.split_at (Cut.plane [-9918,5000,6000,12000,1000,4000,9000,8000,5000,5000,2000,-3000,-4000,2000,-5000,-5000,2000])
      (Expanded.split_at (Cut.plane [-10451,5000,9000,9000,7000,12000,7000,0,3000,0,0,-3000,-2000,-1000,-4000,-3000,-1000])
        part1
        (Expanded.split_at (Cut.plane [-4786,5000,4000,3000,1000,0,1000,12000,4000,8000,3000,-1000,0,-2000,-3000,0,-6000])
          (Expanded.split_at (Cut.plane [-5689,4000,4000,4000,2000,0,1000,12000,2000,7000,2000,-1000,1000,0,-4000,1000,-7000])
            part2
            part3)
          part4))
      (Expanded.split_at (Cut.plane [1548,-3000,-5000,0,-4000,-12000,5000,6000,-5000,-3000,-3000,2000,0,-2000,4000,2000,-2000])
        (Expanded.split_at (Cut.plane [3149,-2000,-2000,-3000,-2000,0,3000,-12000,-3000,-3000,-3000,10000,-10000,-3000,8000,-8000,-3000])
          (Expanded.split_at (Cut.plane [1227,1000,1000,4000,4000,0,3000,7000,5000,0,3000,-10000,3000,3000,-11000,12000,4000])
            (Expanded.split_at (Cut.plane [-1901,3000,3000,4000,2000,0,4000,9000,7000,2000,8000,-10000,-6000,8000,-10000,12000,8000])
              (Expanded.split_at (Cut.plane [-6477,6000,6000,2000,3000,0,9000,7000,12000,4000,6000,-5000,-3000,6000,-5000,6000,6000])
                part5
                part6)
              part7)
            part8)
          (Expanded.split_at (Cut.plane [-8312,4000,5000,4000,6000,2000,4000,11000,0,12000,8000,3000,-2000,7000,11000,-4000,7000])
            (Expanded.split_at (Cut.plane [-8448,4000,5000,4000,4000,1000,2000,12000,4000,8000,6000,-3000,1000,6000,3000,0,6000])
              part9
              (Expanded.split_at (Cut.plane [-5100,4000,6000,0,12000,4000,9000,5000,5000,7000,-3000,0,-2000,-3000,0,0,-3000])
                part10
                part11))
            (Expanded.split_at (Cut.plane [-2148,0,5000,2000,12000,3000,5000,8000,1000,7000,0,-1000,-4000,0,-5000,-5000])
              part12
              (Expanded.split_at (Cut.plane [964,4000,6000,-6000,-4000,0,3000,-2000,6000,12000,-2000,2000,-3000,-2000,0,-5000,-3000])
                part13
                (Expanded.split_at (Cut.plane [1588,1000,7000,-5000,-1000,0,2000,-1000,0,12000,-2000,-1000,-4000,-2000,-2000,-4000,3000])
                  part14
                  (Expanded.split_at (Cut.plane [333,0,5000,-1000,1000,0,6000,-2000,2000,7000,-4000,2000,-3000,-4000,-12000,1000,-1000])
                    (Expanded.split_at (Cut.plane [-723,1000,5000,-2000,-1000,0,4000,-1000,1000,12000,-4000,2000,-2000,-4000,-6000,2000,-5000])
                      part15
                      (Expanded.split_at (Cut.plane [2212,1000,-3000,4000,1000,0,3000,0,1000,12000,3000,-1000,-3000,3000,8000,-10000,-1000])
                        (Expanded.split_at (Cut.plane [735,1000,-2000,3000,0,0,2000,0,1000,12000,2000,-1000,-2000,2000,4000,-6000,8000])
                          (Expanded.split_at (Cut.plane [-371,1000,-1000,3000,0,0,3000,0,1000,12000,1000,0,-2000,1000,2000,-3000,4000])
                            (Expanded.split_at (Cut.plane [-2234,2000,-1000,3000,-1000,0,2000,0,0,12000,1000,0,2000,1000,5000,-1000,-4000])
                              part16
                              (Expanded.split_at (Cut.plane [-3148,1000,-2000,3000,-1000,0,1000,0,1000,12000,1000,1000,1000,1000,-7000,5000,10000])
                                part17
                                part18))
                            part19)
                          part20)
                        (Expanded.split_at (Cut.plane [-187,-1000,2000,-2000,1000,0,1000,0,0,-9000,-1000,0,1000,-1000,12000,0,-5000])
                          part21
                          part22)))
                    part23))))))
        (Expanded.split_at (Cut.plane [3830,-4000,-5000,-1000,-3000,-12000,5000,5000,-4000,-6000,-3000,-1000,0,1000])
          part24
          part25)))
    (Expanded.split_at (Cut.plane [992,-5000,-6000,-2000,0,-12000,3000,3000,-7000,-8000,-6000,1000,2000,2000,5000,6000,7000])
      (Expanded.split_at (Cut.plane [1684,0,-2000,3000,0,0,3000,3000,-2000,-2000,4000,6000,3000,-12000,2000,0,-6000])
        (Expanded.split_at (Cut.plane [-19,1000,0,0,0,0,5000,-5000,0,1000,0,11000,-12000,0,6000,-7000,1000])
          part26
          (Expanded.split_at (Cut.plane [4511,0,2000,-4000,-1000,0,0,-6000,-1000,7000,-4000,8000,-12000,9000,1000,-9000,2000])
            (Expanded.split_at (Cut.plane [-2035,-2000,-6000,12000,2000,0,6000,7000,-3000,-8000,10000,0,5000,-10000,1000,2000,-3000])
              part27
              part28)
            (Expanded.split_at (Cut.plane [1699,0,1000,-1000,-1000,0,2000,0,-2000,12000,-2000,8000,-8000,10000,7000,-8000,9000])
              part29
              (Expanded.split_at (Cut.plane [5206,-1000,6000,-4000,1000,0,3000,-1000,0,12000,-3000,0,-3000,-3000,-11000,-10000,-3000])
                (Expanded.split_at (Cut.plane [1520,-1000,1000,-1000,3000,0,3000,1000,0,6000,-4000,0,0,-4000,-5000,-6000,12000])
                  (Expanded.split_at (Cut.plane [1147,-1000,3000,-2000,3000,0,3000,0,-1000,6000,-3000,-1000,0,-3000,-4000,-6000,12000])
                    (Expanded.split_at (Cut.plane [1317,-1000,4000,-2000,3000,0,3000,-1000,-1000,7000,-3000,-1000,-2000,-3000,-3000,-6000,12000])
                      (Expanded.split_at (Cut.plane [877,-2000,6000,-2000,3000,0,5000,-2000,-1000,9000,-4000,-1000,-4000,-4000,-4000,-4000,12000])
                        (Expanded.split_at (Cut.plane [920,-2000,7000,-3000,4000,0,6000,-3000,-1000,11000,-5000,-1000,-5000,-5000,-4000,-3000,12000])
                          (Expanded.split_at (Cut.plane [665,-2000,7000,-3000,3000,0,5000,-2000,-1000,12000,-4000,-1000,-5000,-4000,-3000,-2000,9000])
                            (Expanded.split_at (Cut.plane [1004,-2000,6000,-3000,2000,0,4000,-1000,-1000,12000,-3000,-1000,-5000,-3000,-2000,-1000,5000])
                              (Expanded.split_at (Cut.plane [1663,-2000,5000,-3000,2000,0,3000,-1000,-1000,12000,-3000,-1000,-4000,-3000,-2000,-1000,1000])
                                part30
                                part31)
                              part32)
                            part33)
                          part34)
                        part35)
                      part36)
                    part37)
                  part38)
                (Expanded.split_at (Cut.plane [2118,1000,4000,-3000,-2000,0,5000,-5000,5000,3000,-1000,5000,-8000,-1000,12000,-1000,-1000])
                  part39
                  (Expanded.split_at (Cut.plane [-1453,1000,5000,-4000,-1000,0,0,-1000,0,8000,-1000,0,0,-1000,12000,1000,2000])
                    (Expanded.split_at (Cut.plane [-3012,2000,7000,-5000,-1000,0,1000,-2000,0,12000,-2000,0,0,-2000,10000,5000,1000])
                      (Expanded.split_at (Cut.plane [1196,1000,5000,-4000,0,0,1000,-1000,0,12000,-2000,0,-6000,-2000,7000,-1000,2000])
                        part40
                        part41)
                      part42)
                    part43))))))
        part44)
      (Expanded.split_at (Cut.plane [3173,-5000,-6000,-2000,-2000,-12000,3000,4000,-6000,-7000,-7000,1000,2000,1000,4000,4000,4000])
        (Expanded.split_at (Cut.plane [-2582,0,-1000,8000,4000,0,4000,12000,-1000,0,7000,0,2000,-8000,-4000,2000,-8000])
          (Expanded.split_at (Cut.plane [771,0,1000,-3000,-1000,0,5000,-7000,1000,2000,-5000,12000,-11000,-1000,10000,-5000])
            (Expanded.split_at (Cut.plane [-510,2000,3000,5000,3000,0,5000,6000,4000,6000,5000,-12000,-11000,5000,-8000,-1000,6000])
              (Expanded.split_at (Cut.plane [-3679,4000,4000,3000,2000,0,6000,7000,6000,9000,5000,-10000,-12000,2000,1000,-1000,4000])
                part45
                (Expanded.split_at (Cut.plane [-5478,-2000,-2000,7000,3000,0,8000,0,-7000,0,10000,12000,-10000,2000,7000,-5000,2000])
                  part46
                  part47))
              part48)
            (Expanded.split_at (Cut.plane [-1857,2000,3000,5000,4000,0,1000,10000,1000,8000,2000,-2000,-12000,6000,0,-8000,8000])
              (Expanded.split_at (Cut.plane [821,-3000,-4000,3000,1000,0,1000,-4000,-2000,-12000,5000,-2000,7000,-5000,2000,3000,-3000])
                (Expanded.split_at (Cut.plane [-2067,5000,9000,-3000,1000,0,2000,2000,4000,12000,2000,-6000,-3000,1000,-2000,-6000,1000])
                  (Expanded.split_at (Cut.plane [-3194,1000,-2000,9000,5000,0,8000,6000,3000,-4000,11000,-12000,0,-2000,6000,-8000,1000])
                    part49
                    part50)
                  part51)
                part52)
              (Expanded.split_at (Cut.plane [4715,2000,5000,-6000,0,0,4000,-2000,1000,12000,-5000,7000,-8000,-4000,4000,-10000,-4000])
                part53
                part54)))
          (Expanded.split_at (Cut.plane [-147,-2000,-2000,8000,3000,0,8000,4000,-3000,-2000,6000,7000,-4000,-12000,3000,-1000,-10000])
            (Expanded.split_at (Cut.plane [-3723,-1000,-2000,3000,0,0,5000,-4000,-5000,-1000,3000,12000,-10000,-2000,8000,-6000])
              part55
              (Expanded.split_at (Cut.plane [-2735,3000,2000,5000,1000,0,7000,6000,6000,6000,2000,-12000,-5000,-1000,-4000,0,5000])
                part56
                part57))
            (Expanded.split_at (Cut.plane [3720,-1000,-2000,5000,2000,0,5000,5000,-2000,-3000,6000,3000,4000,-12000,0,1000,-9000])
              (Expanded.split_at (Cut.plane [1057,-1000,-3000,8000,1000,0,5000,6000,-2000,-3000,10000,2000,4000,-12000,-2000,-1000,-6000])
                (Expanded.split_at (Cut.plane [-4252,3000,1000,11000,0,0,11000,10000,7000,7000,6000,-12000,-10000,-1000,1000,-4000,-1000])
                  part58
                  part59)
                part60)
              part61)))
        (Expanded.split_at (Cut.plane [5832,-5000,-7000,-5000,0,-12000,3000,1000,-6000,-8000,-7000,2000,0,4000,3000,0,4000])
          part62
          part63))))

end Erdos917.Slots.Certificate3940
