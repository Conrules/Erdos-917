import Erdos917.Cases3930Part01
import Erdos917.Cases3930Part02
import Erdos917.Cases3930Part03
import Erdos917.Cases3930Part04
import Erdos917.Cases3930Part05
import Erdos917.Cases3930Part06
import Erdos917.Cases3930Part07
import Erdos917.Cases3930Part08
import Erdos917.Cases3930Part09
import Erdos917.Cases3930Part10
import Erdos917.Cases3930Part11
import Erdos917.Cases3930Part12
import Erdos917.Cases3930Part13
import Erdos917.Cases3930Part14
import Erdos917.Cases3930Part15
import Erdos917.Cases3930Part16
import Erdos917.Cases3930Part17
import Erdos917.Cases3930Part18
import Erdos917.Cases3930Part19
import Erdos917.Cases3930Part20
import Erdos917.Cases3930Part21
import Erdos917.Cases3930Part22
import Erdos917.Cases3930Part23
import Erdos917.Cases3930Part24
import Erdos917.Cases3930Part25
import Erdos917.Cases3930Part26
import Erdos917.Cases3930Part27
import Erdos917.Cases3930Part28
import Erdos917.Cases3930Part29
import Erdos917.Cases3930Part30
import Erdos917.Cases3930Part31
import Erdos917.Cases3930Part32
import Erdos917.Cases3930Part33
import Erdos917.Cases3930Part34
import Erdos917.Cases3930Part35
import Erdos917.Cases3930Part36
import Erdos917.Cases3930Part37
import Erdos917.Cases3930Part38
import Erdos917.Cases3930Part39
import Erdos917.Cases3930Part40
import Erdos917.Cases3930Part41
import Erdos917.Cases3930Part42
import Erdos917.Cases3930Part43
import Erdos917.Cases3930Part44
import Erdos917.Cases3930Part45
import Erdos917.Cases3930Part46
import Erdos917.Cases3930Part47
import Erdos917.Cases3930Part48
import Erdos917.Cases3930Part49
import Erdos917.Cases3930Part50
import Erdos917.Cases3930Part51
import Erdos917.Cases3930Part52
import Erdos917.Cases3930Part53
import Erdos917.Cases3930Part54
import Erdos917.Cases3930Part55
import Erdos917.Cases3930Part56
import Erdos917.Cases3930Part57
import Erdos917.Cases3930Part58
import Erdos917.Cases3930Part59
import Erdos917.Cases3930Part60
import Erdos917.Cases3930Part61
import Erdos917.Cases3930Part62
import Erdos917.Cases3930Part63

/-! Each linear test covers both of its closed half-spaces. The complete tree joins all 1205 leaves. -/

namespace Erdos917.Slots.Certificate3930

set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

theorem result : Expanded.Proves systemRows 3930 :=
  (Expanded.split_at (Cut.plane [279,0,0,1000,2000,0,5000,-1000,0,-1000,0,5000,-6000,-3000,3000,-6000,-3000])
    (Expanded.split_at (Cut.plane [3910,-1000,-1000,-6000,-3000,0,-4000,-6000,0,0,0,4000,0,1000,5000,1000,1000])
      (Expanded.split_at (Cut.plane [1706,-2000,-1000,3000,5000,0,2000,4000,-3000,-3000,-3000,-4000,-1000,-6000,-5000,-2000,-6000])
        (Expanded.split_at (Cut.plane [905,-1000,-2000,-1000,-3000,-5000,5000,-2000,1000,-2000,-1000,6000,-5000,-1000,6000,-4000,-1000])
          (Expanded.split_at (Cut.plane [1725,0,0,-1000,-1000,0,-3000,2000,0,0,1000,-4000,6000,1000,-3000,5000,1000])
            (Expanded.split_at (Cut.ratio 0 1500 10000)
              (Expanded.split_at (Cut.plane [-1455,-1000,-1000,2000,2000,0,3000,-1000,-3000,0,1000,5000,-6000,0,2000,-1000])
                (Expanded.split_at (Cut.plane [-913,-1000,-1000,-1000,0,-1000,0,-1000,-6000,0,-2000,4000,0,-2000,4000,6000,-2000])
                  part1
                  (Expanded.split_at (Cut.plane [-1342,-2000,-1000,4000,6000,1000,0,5000,-6000,0,4000,-1000,-2000,4000,-3000,3000,6000])
                    (Expanded.split_at (Cut.plane [41,0,-1000,-3000,-1000,-1000,-1000,-2000,-6000,0,-6000,5000,2000,-6000,5000,5000])
                      part2
                      (Expanded.split_at (Cut.plane [-225,0,0,0,1000,1000,0,0,0,0,0,-1000,-1000,1000,-1000,-1000,6000])
                        part3
                        part4))
                    part5))
                (Expanded.split_at (Cut.plane [1086,0,3000,0,3000,4000,1000,-2000,5000,1000,2000,-5000,-1000,0,-4000,-6000])
                  (Expanded.split_at (Cut.plane [430,-2000,2000,1000,6000,3000,2000,-2000,0,0,0,-1000,-4000,-1000,-3000,-4000,-1000])
                    (Expanded.split_at (Cut.plane [-413,0,-3000,1000,-2000,-3000,-1000,4000,-6000,-1000,-1000,2000,2000,-1000,2000,5000,-1000])
                      part6
                      part7)
                    (Expanded.split_at (Cut.plane [-1140,-2000,-3000,5000,5000,0,2000,3000,-6000,-3000,4000,2000,-4000,4000,-1000,-2000,4000])
                      part8
                      part9))
                  part10))
              part11)
            (Expanded.split_at (Cut.ratio 0 1500 10000)
              (Expanded.split_at (Cut.plane [928,-1000,2000,2000,6000,4000,0,1000,1000,0,2000,-6000,0,2000,-5000,-2000,2000])
                (Expanded.split_at (Cut.plane [242,-1000,2000,1000,6000,4000,0,-1000,-1000,0,1000,-3000,-1000,0,-3000,-2000])
                  part12
                  part13)
                part14)
              part15))
          (Expanded.split_at (Cut.plane [1846,-2000,-3000,-1000,-2000,-6000,2000,2000,-1000,-1000,0,1000,1000,0,1000,1000])
            (Expanded.split_at (Cut.ratio 0 1500 10000)
              (Expanded.split_at (Cut.ratio 1 1500 10000)
                (Expanded.split_at (Cut.plane [-342,-1000,0,3000,2000,0,2000,1000,-2000,1000,3000,1000,-6000,3000,-3000,-1000,3000])
                  part16
                  part17)
                part18)
              part19)
            part20))
        (Expanded.split_at (Cut.plane [-1132,-1000,-1000,2000,2000,-1000,6000,0,-2000,-2000,0,5000,-4000,-6000,3000,-3000,-6000])
          (Expanded.split_at (Cut.plane [243,-2000,-2000,-1000,0,-1000,-3000,0,-6000,0,0,5000,-1000,0,5000,1000])
            part21
            part22)
          (Expanded.split_at (Cut.plane [-310,0,-1000,2000,0,0,2000,2000,-1000,0,1000,3000,3000,-6000,1000,3000,-5000])
            (Expanded.split_at (Cut.ratio 0 1500 10000)
              (Expanded.split_at (Cut.plane [-2858,0,0,0,-1000,0,1000,-2000,-2000,0,0,6000,-2000,1000,4000,1000,4000])
                part23
                (Expanded.split_at (Cut.plane [2172,-2000,-1000,5000,4000,1000,1000,5000,-4000,-1000,4000,-5000,0,-6000,-5000,-2000,-6000])
                  (Expanded.split_at (Cut.plane [660,-3000,-3000,4000,4000,0,4000,-1000,-6000,-5000,4000,4000,-5000,2000,0,-6000,2000])
                    (Expanded.split_at (Cut.plane [-707,-1000,-3000,0,-1000,-3000,1000,1000,-5000,-2000,-4000,6000,0,0,4000,4000])
                      part24
                      part25)
                    part26)
                  part27))
              part28)
            part29)))
      part30)
    (Expanded.split_at (Cut.plane [871,-1000,-1000,1000,2000,0,1000,3000,0,-1000,-1000,-2000,3000,-6000,-3000,1000,-6000])
      (Expanded.split_at (Cut.plane [948,-1000,-2000,-4000,-4000,-3000,-3000,-1000,0,0,1000,0,6000,1000,2000,6000,1000])
        (Expanded.split_at (Cut.plane [-578,-1000,-2000,0,1000,0,0,-1000,-1000,-6000,0,-2000,5000,-1000,-1000,5000,-1000])
          (Expanded.split_at (Cut.plane [1183,0,-1000,-1000,0,0,2000,-4000,0,-3000,1000,6000,-2000,2000,5000,0,2000])
            (Expanded.split_at (Cut.plane [2876,-1000,-3000,2000,3000,-2000,4000,2000,-1000,-4000,-4000,-2000,-5000,-4000,0,-4000,-6000])
              part31
              part32)
            (Expanded.split_at (Cut.plane [363,-1000,-3000,0,0,-2000,0,-1000,0,-6000,0,0,2000,0,5000,2000])
              part33
              part34))
          (Expanded.split_at (Cut.ratio 1 1500 10000)
            (Expanded.split_at (Cut.plane [-860,0,0,0,0,0,-3000,3000,-1000,3000,-1000,-6000,4000,3000,-5000,2000,3000])
              part35
              part36)
            part37))
        (Expanded.split_at (Cut.plane [2305,-1000,-4000,-2000,-2000,-6000,1000,2000,0,-1000,-1000,1000,1000,-1000,1000,1000,-1000])
          (Expanded.split_at (Cut.plane [3730,-1000,-1000,-4000,-3000,0,-2000,-6000,0,0,0,3000,0,1000,3000,1000,1000])
            (Expanded.split_at (Cut.ratio 1 1500 10000)
              (Expanded.split_at (Cut.plane [-406,-1000,0,1000,2000,0,-1000,3000,0,-1000,-1000,-6000,3000,-1000,-2000,1000,-4000])
                (Expanded.split_at (Cut.plane [-2227,-1000,-1000,4000,5000,0,6000,1000,0,-5000,4000,-3000,-1000,4000,5000,-2000,4000])
                  (Expanded.split_at (Cut.plane [-15,0,0,0,0,0,-1000,1000,0,0,0,-2000,0,0,-3000,0,6000])
                    part38
                    part39)
                  part40)
                (Expanded.split_at (Cut.plane [-1594,-2000,-2000,5000,6000,0,3000,3000,-4000,-6000,3000,-4000,3000,1000,-1000,-1000,1000])
                  (Expanded.split_at (Cut.plane [630,0,0,-1000,-1000,0,0,-2000,0,-2000,-1000,2000,0,-1000,3000,0,-6000])
                    part41
                    (Expanded.split_at (Cut.plane [751,0,0,-1000,-1000,0,0,-1000,0,-1000,0,2000,0,0,2000,0,-6000])
                      part42
                      part43))
                  part44))
              part45)
            part46)
          part47))
      (Expanded.split_at (Cut.plane [-300,0,0,-1000,0,0,0,-2000,0,1000,-2000,-2000,-5000,6000,-1000,-3000,4000])
        part48
        (Expanded.split_at (Cut.plane [-1060,0,0,1000,0,-1000,-1000,4000,0,-1000,0,-4000,6000,-3000,-2000,4000,-1000])
          (Expanded.split_at (Cut.plane [-1960,0,-1000,-3000,-3000,-3000,-1000,-1000,1000,-1000,0,0,3000,5000,3000,5000,6000])
            part49
            (Expanded.split_at (Cut.ratio 1 1500 10000)
              (Expanded.split_at (Cut.plane [-234,0,-1000,0,-1000,0,1000,-2000,0,-3000,0,5000,2000,-3000,6000,1000,-1000])
                (Expanded.split_at (Cut.plane [-10,-1000,-2000,5000,3000,0,6000,0,-1000,-5000,4000,4000,-3000,-3000,2000,-4000,-1000])
                  (Expanded.split_at (Cut.ratio 0 2000 10000)
                    part50
                    (Expanded.split_at (Cut.plane [-1050,0,0,1000,0,0,-2000,2000,2000,-2000,1000,-6000,5000,-1000,-1000,1000,6000])
                      part51
                      part52))
                  part53)
                part54)
              part55))
          (Expanded.split_at (Cut.plane [-2196,0,-2000,-3000,-4000,-4000,-1000,-1000,1000,0,-1000,3000,3000,5000,5000,5000,6000])
            (Expanded.split_at (Cut.ratio 0 1500 10000)
              (Expanded.split_at (Cut.plane [201,0,-1000,2000,0,0,3000,0,-1000,-1000,1000,5000,-2000,-6000,1000,-1000,-1000])
                (Expanded.split_at (Cut.plane [-2131,-1000,-1000,0,0,0,0,-2000,-3000,-1000,0,6000,0,4000,3000,2000,3000])
                  part56
                  part57)
                part58)
              part59)
            (Expanded.split_at (Cut.plane [355,-1000,-3000,-2000,-3000,-5000,2000,2000,1000,1000,-3000,6000,2000,-1000,6000,4000,-1000])
              (Expanded.split_at (Cut.ratio 1 1500 10000)
                (Expanded.split_at (Cut.ratio 0 2000 10000)
                  part60
                  part61)
                part62)
              part63))))))

end Erdos917.Slots.Certificate3930
