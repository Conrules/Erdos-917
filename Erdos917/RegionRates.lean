import Erdos917.RegionUnits

/-!
# The cubic and degree budgets in the finite deletion theorem
-/

namespace Erdos917.Region
open Finset
open scoped Classical

open SimpleGraph Profile

variable {V : Type*} {G : SimpleGraph V} {U S T A B C W : Finset V}
  {x y z u v w : V} {r b c d k : ℕ} {f : V → Fin 5} {L : V → V → Prop}
  {F : V → V → V → Fin 5} {R : V → V → Prop} {n e μ : ℕ}
  {a δ η ζ : ℝ}

theorem UnitChoice.scale (h : UnitChoice a n b c d k) : Scale n b c d := by
  obtain ⟨_,q,r,s,_⟩ := small_powers h.pos h.small
  have pos := h.pos
  have nn : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
  refine ⟨h.basic.1,?_,?_,?_,?_,?_⟩
  · have le : (b:ℝ) ≤ c := by
      linarith only [h.bu,h.cl,mul_le_mul_of_nonneg_right (q.trans r) nn,
        mul_nonneg (sq_nonneg a) nn]
    exact_mod_cast le
  · have le : (c:ℝ) ≤ d := by
      linarith only [h.cu,h.dl,mul_le_mul_of_nonneg_right s nn]
    exact_mod_cast le
  · have le : (n:ℝ)*n*(3*b) ≤ (c:ℝ)*c*c := by
      have l := pow_le_pow_left₀ (by positivity) h.cl 3
      have z := mul_le_mul_of_nonneg_left h.bu (show 0 ≤ (n:ℝ)*n by positivity)
      linarith only [l,z,show 0 ≤ a^6*(n:ℝ)^3 by positivity]
    exact_mod_cast le
  · have le : (n:ℝ)*b ≤ (c:ℝ)*c := by
      have l := pow_le_pow_left₀ (by positivity) h.cl 2
      have z := mul_le_mul_of_nonneg_left h.bu nn
      have m := mul_le_mul_of_nonneg_right q (sq_nonneg (n:ℝ))
      linarith only [l,z,m,show 0 ≤ a^6*(n:ℝ)^2 by positivity]
    exact_mod_cast le
  · have le : (n:ℝ)*c ≤ (d:ℝ)*d := by
      have l := pow_le_pow_left₀ (by positivity) h.dl 2
      have z := mul_le_mul_of_nonneg_left h.cu nn
      linarith only [l,z,show 0 ≤ a^2*(n:ℝ)^2 by positivity]
    exact_mod_cast le

theorem UnitChoice.pay (h : UnitChoice a n b c d k) (ex : (e:ℝ) ≤ rate a*n^2) :
    6*n^4*(5*k+1) + 4*e*n^3 ≤ b*b*b*(d*d) := by
  have ap := h.pos
  have p := pow_le_pow_left₀ (by positivity) h.bl 3
  have q := pow_le_pow_left₀ (by positivity) h.dl 2
  have lower := mul_le_mul p q (by positivity) (by positivity)
  have row := mul_le_mul_of_nonneg_left h.ku (show 0 ≤ (n:ℝ)^4 by positivity)
  have err := mul_le_mul_of_nonneg_right ex (show 0 ≤ (n:ℝ)^3 by positivity)
  have le : 6*(n:ℝ)^4*(5*k+1)+4*(e:ℝ)*n^3 ≤ (b:ℝ)*b*b*(d*d) := by
    unfold rate at row err
    linarith only [lower,row,err,show 0 ≤ a^20*(n:ℝ)^5 by positivity]
  exact_mod_cast le

theorem UnitChoice.finite [Fintype V] (h : UnitChoice a (Fintype.card V) b c d k)
    (crit : EdgeCritical G 5) (low : MatchingBound G μ)
    (small : 30*(μ:ℝ) ≤ rate a ^ 4 * Fintype.card V) (depth : Deep G S (2*d)) :
    ∃ W ⊆ S, (S.card:ℝ) ≤ W.card+3*a^2*Fintype.card V ∧ Three G W := by
  have ex := matching_exceptions crit low (rate_pos h.pos) h.kb small
  obtain ⟨_,bd,dn,rb,bill⟩ := h.basic
  obtain ⟨W,sub,cost,color⟩ := trim_finite crit depth h.scale dn bd rb le_rfl (h.pay ex)
  have sum : (S.card:ℝ) ≤ W.card+(b:ℝ)+c := by exact_mod_cast cost
  exact ⟨W,sub,by linarith only [sum,bill],color⟩

end Erdos917.Region
