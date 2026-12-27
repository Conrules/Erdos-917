import Erdos917.ShiftSystem

/-!
# Eliminating the three intermediate counts for anchor replacement
-/

namespace Erdos917.Accounts

variable {P Q R U V r A B z M L t : ℝ}

theorem combine_shift (need : r ≤ P) (cap : P+Q ≤ U) (bill : R ≤ V)
    (rank : 2*t*L*(z*(A+L*B)-2*(2*P+R+2*L*M)) ≤ t^2*((A-L*B)^2+4*L*Q)+(L*z)^2)
    (hL : 0 ≤ L) (ht : 2 ≤ t) :
    2*t*L*(z*(A+L*B)-2*(t*U-(t-2)*r+V+2*L*M)) ≤ t^2*(A-L*B)^2+(L*z)^2 := by
  have pos : 0 ≤ t := by linarith only [ht]
  have charge : t*Q+2*P+R ≤ t*U-(t-2)*r+V := by
    linarith only [mul_le_mul_of_nonneg_left need (sub_nonneg.mpr ht),
      mul_le_mul_of_nonneg_left cap pos,bill]
  linarith only [rank,mul_le_mul_of_nonneg_left charge (show 0 ≤ t*L by positivity)]

theorem shift_slope {h w : ℝ} (hh : 0 < h) (bound : 0 ≤ 4*h*(U-P)+w^2) :
    P ≤ U+w^2/(4*h) := by
  rw [← sub_le_iff_le_add',le_div_iff₀ (by positivity : 0 < 4*h)]
  linarith only [bound]

variable {n a S c b d y v X m j D E H I J k h p f : ℝ}

theorem Reanchored.bound (src : Reanchored n a S c b d y v z X m j D E H I J M)
    (hk : 0 ≤ k) (hh : 0 < h) (hp : 0 ≤ p) (hf : 0 < f)
    (hL : 0 ≤ L) (ht : 2 ≤ t) :
    let g := y+X
    let A := 2*g-c
    let B := 2*v-b-j
    let r := z*(d+g+v-n)+E+J-M
    let cap := (2*k+1)*(D+H)-2*k*m*(2*n-S-c-b)+g*(c-g)+I+4*m*X+
      ((1+h)*(g-2*m)-k*h*(a+0.758*n-2*c-b))^2/(4*h)
    let bill := p*(D+H+E)+((1+f)*((2*z+g)/4)-(p/2)*f*(2*n-2*c-2*b-d))^2/(4*f)
    2*t*L*(z*(A+L*B)-2*(t*cap-(t-2)*r+bill+2*L*M)) ≤ t^2*(A-L*B)^2+(L*z)^2 := by
  obtain ⟨P,Q,R,lower,upper,charge,rank⟩ := src
  exact combine_shift lower (shift_slope hh (upper k h hk hh.le))
    (shift_slope hf (charge p f hp hf.le)) (rank L t hL (by linarith only [ht])) hL ht

end Erdos917.Accounts