import Erdos917.ProfileShore
import Erdos917.Profile79

/-!
# A 79 percent bound from finite edge counts and bridge certificates
-/

namespace Erdos917.Profile
open Finset
open scoped Classical

open ColumnElim

variable {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
  {a q β w α D : ℝ} {N : Y → Finset X} {H : Y → Finset Z}
  {u : Y → ℝ} {seen : Y → Prop} {loss : Z → ℝ}

theorem Shore.total (s : Shore N H a q β w u seen)
    (ha : 0 < a) :
    (∑ y, ((N y).card:ℝ)) + a^2*q*(∑ y, 1/a*u y) =
      a^2*(1+q-β) := by
  rw [Finset.mul_sum,← sum_add_distrib]
  have e (y : Y) : ((N y).card:ℝ)+a^2*q*(1/a*u y) = a := by
    rw [s.edge]
    field_simp
    ring
  simp only [e,sum_const,card_univ,nsmul_eq_mul,s.sideSize]
  ring

variable {θ : ℝ} {M : Z → Finset X} {K : Z → Finset Y}
  {v : Z → ℝ} {good : Z → Prop}

theorem two_shores (ha : 0 < a) (hq : 0 < q) (band : q ≤ θ)
    (half : θ ≤ 1/2) (w0 : 0 ≤ w)
    (s : Shore N H a q θ w u (fun _ => True)) (t : Shore M K a q (1-θ) w v good)
    (hidden : ∀ z, ¬good z → θ ≤ q*v z)
    (many : a^2*(1+q) ≤ (∑ y, ((N y).card:ℝ)) + ∑ z, ((M z).card:ℝ)) :
    100*(2+2*q) < 79*(2+2*q+w) := by
  have qh := band.trans half
  by_cases ww : w ≤ 1
  · have left := s.fit ha hq qh band (by linarith only [qh,half]) ww
    have right := t.fit ha hq qh (by linarith only [qh,half])
      (by linarith only [band]) ww
    apply size_79 hq band half w0 left right hidden
    apply le_of_mul_le_mul_left _ (mul_pos (pow_pos ha 2) hq)
    linarith only [many,s.total ha,t.total ha]
  · linarith only [ww,qh]

end Erdos917.Profile
