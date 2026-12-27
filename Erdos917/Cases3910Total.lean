import Erdos917.Cases3910Part01
import Erdos917.Cases3910Part02
import Erdos917.Cases3910Part03
import Erdos917.Cases3910Part04
import Erdos917.Cases3910Part05
import Erdos917.Cases3910Part06
import Erdos917.Cases3910Part07
import Erdos917.Cases3910Part08
import Erdos917.Cases3910Part09
import Erdos917.Cases3910Part10
import Erdos917.Cases3910Part11
import Erdos917.Cases3910Part12
import Erdos917.Cases3910Part13
import Erdos917.Cases3910Part14
import Erdos917.Cases3910Part15
import Erdos917.Cases3910Part16
import Erdos917.Cases3910Part17
import Erdos917.Cases3910Part18
import Erdos917.Cases3910Part19
import Erdos917.Cases3910Part20
import Erdos917.Cases3910Part21
import Erdos917.Cases3910Part22
import Erdos917.Cases3910Part23
import Erdos917.Cases3910Part24
import Erdos917.Cases3910Part25
import Erdos917.Cases3910Part26
import Erdos917.Cases3910Part27
import Erdos917.Cases3910Part28
import Erdos917.Cases3910Part29
import Erdos917.Cases3910Part30
import Erdos917.Cases3910Part31
import Erdos917.Cases3910Part32
import Erdos917.Cases3910Part33
import Erdos917.Cases3910Part34
import Erdos917.Cases3910Part35
import Erdos917.Cases3910Part36
import Erdos917.Cases3910Part37
import Erdos917.Cases3910Part38
import Erdos917.Cases3910Part39
import Erdos917.Cases3910Part40
import Erdos917.Cases3910Part41
import Erdos917.Cases3910Part42
import Erdos917.Cases3910Part43
import Erdos917.Cases3910Part44
import Erdos917.Cases3910Part45
import Erdos917.Cases3910Part46
import Erdos917.Cases3910Part47

/-! Each linear test covers both of its closed half-spaces. The complete tree joins all 475 leaves. -/

namespace Erdos917.Slots.Certificate3910

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

theorem result : Expanded.Proves systemRows 3910 :=
  (Expanded.split_at (Cut.plane [1981,0,0,-3000,-2000,0,-5000,-3000,0,0,0,-2000,1000,6000,-1000,2000,6000])
    (Expanded.split_at (Cut.plane [604,0,-1000,1000,2000,0,0,4000,-1000,-1000,0,-4000,4000,-5000,-4000,2000,-6000])
      (Expanded.split_at (Cut.plane [-1049,0,-2000,-1000,-2000,-3000,-1000,3000,0,0,-1000,-1000,6000,-1000,1000,6000,-1000])
        (Expanded.split_at (Cut.plane [1928,-1000,-1000,-4000,-2000,-1000,-1000,-6000,0,-3000,0,1000,4000,0,3000,4000])
          (Expanded.split_at (Cut.ratio 1 1000 10000)
            (Expanded.split_at (Cut.plane [-3310,-1000,-1000,1000,-1000,0,-2000,0,-1000,-5000,1000,0,6000,3000,2000,5000,6000])
              part1
              part2)
            part3)
          part4)
        (Expanded.split_at (Cut.plane [2129,-1000,-4000,-2000,-2000,-6000,1000,2000,0,-1000,-1000,0,2000,-1000,1000,2000,-1000])
          (Expanded.split_at (Cut.ratio 1 1500 10000)
            (Expanded.split_at (Cut.plane [-728,0,0,1000,2000,0,-1000,4000,0,1000,0,-6000,2000,1000,-6000,0,1000])
              part5
              (Expanded.split_at (Cut.ratio 0 1500 10000)
                (Expanded.split_at (Cut.ratio 2 750 10000)
                  part6
                  (Expanded.split_at (Cut.plane [349,0,0,0,1000,0,-2000,3000,0,0,-1000,-6000,3000,-1000,-4000,0,-1000])
                    part7
                    part8))
                part9))
            part10)
          (Expanded.split_at (Cut.plane [2615,-1000,-3000,-3000,-2000,-6000,2000,0,0,-1000,0,3000,0,0,3000])
            (Expanded.split_at (Cut.ratio 1 1500 10000)
              (Expanded.split_at (Cut.plane [-403,0,-2000,4000,3000,0,6000,2000,0,-1000,1000,2000,-5000,-3000,1000,-5000,-3000])
                (Expanded.split_at (Cut.plane [-2247,-1000,-1000,5000,4000,0,3000,5000,-2000,-1000,3000,-6000,-1000,3000,-4000,-1000,3000])
                  (Expanded.split_at (Cut.plane [4183,-1000,1000,-5000,-3000,0,-6000,-4000,-1000,0,-2000,1000,4000,-4000,-1000,2000,-4000])
                    part11
                    part12)
                  part13)
                part14)
              part15)
            (Expanded.split_at (Cut.plane [2291,-1000,-3000,-3000,-3000,-6000,-1000,1000,0,0,1000,0,2000,3000,1000,2000,3000])
              part16
              part17))))
      (Expanded.split_at (Cut.plane [1591,0,-1000,1000,1000,0,3000,1000,-1000,-1000,1000,4000,-2000,-6000,2000,-2000,-5000])
        (Expanded.split_at (Cut.ratio 1 1500 10000)
          (Expanded.split_at (Cut.plane [1533,0,0,1000,2000,0,-1000,3000,0,0,0,-6000,1000,1000,-5000,-1000,-1000])
            (Expanded.split_at (Cut.plane [-331,-1000,-1000,5000,4000,0,5000,3000,-1000,-1000,1000,-3000,-5000,-1000,-5000,-6000,-2000])
              (Expanded.split_at (Cut.plane [-925,-1000,0,3000,2000,0,1000,4000,-1000,0,-1000,-6000,0,2000,-5000,0,2000])
                part18
                part19)
              part20)
            (Expanded.split_at (Cut.plane [275,-1000,-1000,-1000,-1000,0,-4000,1000,-4000,0,-1000,1000,5000,1000,2000,6000,2000])
              part21
              part22))
          part23)
        (Expanded.split_at (Cut.ratio 1 1500 10000)
          part24
          part25)))
    (Expanded.split_at (Cut.plane [2378,-1000,-1000,-4000,-1000,0,-1000,-5000,0,0,0,6000,-3000,0,5000,-2000])
      (Expanded.split_at (Cut.plane [1607,-1000,-1000,-4000,-3000,0,-5000,-3000,-3000,0,0,6000,-1000,0,6000,1000])
        part26
        (Expanded.split_at (Cut.plane [3710,-2000,-2000,-3000,-2000,-1000,-6000,0,-3000,0,0,1000,2000,0,1000,2000])
          (Expanded.split_at (Cut.plane [1563,-2000,-3000,0,-3000,-6000,2000,2000,-1000,-1000,0,1000,1000,0,1000,1000])
            (Expanded.split_at (Cut.ratio 0 1500 10000)
              (Expanded.split_at (Cut.ratio 2 750 10000)
                part27
                (Expanded.split_at (Cut.plane [-21,0,0,0,-2000,0,-3000,1000,-1000,0,1000,-3000,6000,1000,0,4000,1000])
                  part28
                  (Expanded.split_at (Cut.ratio 0 2000 10000)
                    part29
                    part30)))
              part31)
            part32)
          part33))
      (Expanded.split_at (Cut.plane [4056,-1000,-1000,-6000,-2000,0,-6000,-4000,0,0,0,0,4000,0,1000,4000])
        (Expanded.split_at (Cut.plane [1799,-2000,-3000,-1000,-2000,-6000,2000,2000,0,-1000,0,1000,1000,0,1000,1000])
          (Expanded.split_at (Cut.plane [2353,-1000,-1000,-1000,-1000,0,2000,-6000,0,-4000,0,3000,-1000,0,3000,-1000])
            (Expanded.split_at (Cut.ratio 1 1500 10000)
              (Expanded.split_at (Cut.ratio 2 600 10000)
                part34
                (Expanded.split_at (Cut.plane [-303,0,0,0,2000,0,-1000,3000,-1000,0,-1000,-6000,3000,-1000,-3000,1000,-1000])
                  part35
                  part36))
              part37)
            part38)
          part39)
        (Expanded.split_at (Cut.plane [4895,-1000,-1000,-6000,-2000,0,-5000,-5000,0,0,0,1000,1000,0,2000,1000])
          (Expanded.split_at (Cut.plane [1966,-2000,-3000,-1000,-3000,-6000,2000,2000,0,-1000,0,1000,0,0,1000,1000])
            (Expanded.split_at (Cut.ratio 0 1500 10000)
              (Expanded.split_at (Cut.ratio 1 1500 10000)
                (Expanded.split_at (Cut.ratio 2 500 10000)
                  part40
                  (Expanded.split_at (Cut.plane [1541,-1000,-2000,1000,-5000,0,-4000,0,-4000,-2000,-6000,1000,1000,-6000,1000,2000,-6000])
                    part41
                    part42))
                part43)
              part44)
            part45)
          (Expanded.split_at (Cut.plane [2269,-2000,-3000,-1000,-3000,-6000,0,2000,0,0,0,0,1000,0,1000,1000])
            part46
            part47)))))

end Erdos917.Slots.Certificate3910
