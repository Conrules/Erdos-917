import Erdos917.ProfileCellsA
import Erdos917.ProfileCellsB
import Erdos917.ProfileCellsC
import Erdos917.ProfileCellsD
import Erdos917.ProfileCellsE

/-!
# The 79 percent bound under two moment conditions
-/

namespace Erdos917.Profile
open Finset
open scoped Classical

set_option maxHeartbeats 4000000 in
theorem coverage : Covered ⟨0,base/2,0,base/2⟩ :=
  split_q 16384
    (split_theta 16384
      (split_q 8192 cell000 cell001)
      (split_q 8192
        (split_theta 24576
          cell002
          (split_q 4096 cell003 cell004))
        (split_theta 24576
          (split_q 12288
            cell005
            (split_theta 20480 cell006 cell007))
          (split_q 12288
            (split_theta 28672 cell008 cell009)
            (split_theta 28672
              (split_q 14336 cell010 cell011)
              (split_q 14336 cell012 cell013))))))
    (split_q 24576
      (split_theta 24576
        (split_q 20480
          (split_theta 20480
            cell014
            (split_q 18432 cell015 cell016))
          (split_q 22528 cell017 cell018))
        (split_q 20480
          (split_theta 28672
            (split_q 18432
              (split_theta 26624 cell019 cell020)
              (split_theta 26624
                cell021
                (split_q 19456 cell022 cell023)))
            (split_q 18432
              (split_theta 30720 cell024 cell025)
              (split_theta 30720
                (split_q 19456 cell026 cell027)
                (split_q 19456 cell028 cell029))))
          (split_theta 28672
            (split_q 22528
              (split_theta 26624
                cell030
                (split_q 21504 cell031 cell032))
              (split_theta 26624
                cell033
                (split_q 23552 cell034 cell035)))
            (split_q 22528
              (split_theta 30720
                (split_q 21504
                  (split_theta 29696 cell036 cell037)
                  (split_theta 29696
                    cell038
                    (split_q 22016 cell039 cell040)))
                (split_q 21504
                  (split_theta 31744 cell041 cell042)
                  (split_theta 31744
                    (split_q 22016 cell043 cell044)
                    (split_q 22016
                      cell045
                      (split_theta 32256 cell046 cell047)))))
              (split_theta 30720
                (split_q 23552
                  (split_theta 29696
                    cell048
                    (split_q 23040 cell049 cell050))
                  (split_theta 29696
                    cell051
                    (split_q 24064 cell052 cell053)))
                (split_q 23552
                  (split_theta 31744
                    (split_q 23040
                      (split_theta 31232 cell054 cell055)
                      (split_theta 31232
                        cell056
                        (split_q 23296 cell057 cell058)))
                    (split_q 23040
                      (split_theta 32256 cell059 cell060)
                      (split_theta 32256
                        (split_q 23296 cell061 cell062)
                        (split_q 23296 cell063 cell064))))
                  (split_theta 31744
                    (split_q 24064
                      (split_theta 31232 cell065 cell066)
                      (split_theta 31232 cell067 cell068))
                    (split_q 24064
                      (split_theta 32256
                        (split_q 23808 cell069 cell070)
                        (split_q 23808 cell071 cell072))
                      (split_theta 32256
                        (split_q 24320 cell073 cell074)
                        (split_q 24320
                          (split_theta 32512 cell075 cell076)
                          cell077))))))))))
      (split_q 28672
        (split_theta 28672
          (split_q 26624
            (split_theta 26624
              cell078
              (split_q 25600 cell079 cell080))
            cell081)
          (split_q 26624
            (split_theta 30720
              (split_q 25600
                (split_theta 29696
                  cell082
                  (split_q 25088 cell083 cell084))
                (split_theta 29696
                  cell085
                  (split_q 26112 cell086 cell087)))
              (split_q 25600
                (split_theta 31744
                  (split_q 25088 cell088 cell089)
                  (split_q 25088
                    (split_theta 32256
                      cell090
                      (split_q 24832 cell091 cell092))
                    (split_theta 32256 cell093 cell094)))
                (split_theta 31744
                  (split_q 26112 cell095 cell096)
                  (split_q 26112 cell097 cell098))))
            (split_theta 30720
              (split_q 27648 cell099 cell100)
              (split_q 27648
                (split_theta 31744
                  (split_q 27136 cell101 cell102)
                  (split_q 27136 cell103 cell104))
                (split_theta 31744 cell105 cell106)))))
        (split_q 30720
          (split_theta 30720
            cell107
            (split_q 29696 cell108 cell109))
          cell110)))

variable {X Y : Type*} [Fintype X] [Fintype Y]
  {p u : X → ℝ} {m v : Y → ℝ} {seen : Y → Prop} {q θ w : ℝ}
  {r : Window} {C : Certificate}

/-- The core has normalized mass 2+2q and the remaining mass is w.
The budget is the bound on missing cross edges counted from the
largest part. Only the two stated moment estimates enter this step. -/
theorem size_79 (q0 : 0 < q) (band : q ≤ θ) (half : θ ≤ 1/2) (w0 : 0 ≤ w)
    (left : Fits q θ w p u (fun _ => True))
    (right : Fits q (1-θ) w m v seen) (missing : ∀ y, ¬seen y → θ ≤ q*v y)
    (budget : (∑ x, p x*u x) + (∑ y, m y*v y) ≤ 1) :
    100*(2+2*q) < 79*(2+2*q+w) := by
  by_contra! he
  have r : Range q θ w := ⟨q0,band,half,w0,by linarith only [he]⟩
  exact (joint_floor coverage r left right missing).not_ge budget

end Erdos917.Profile
