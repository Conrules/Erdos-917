import Erdos917.RegionFinite

/-!
# Rounding four scales with explicit dependence on the degree margin
-/

namespace Erdos917.Region
open Finset
open scoped Classical

open SimpleGraph Profile

variable {V : Type*} {G : SimpleGraph V} {U S T A B C W : Finset V}
  {x y z u v w : V} {r b c d k : ℕ} {f : V → Fin 5} {L : V → V → Prop}
  {F : V → V → V → Fin 5} {R : V → V → Prop} {n e μ : ℕ}
  {a δ η ζ : ℝ}

noncomputable def rate (a : ℝ) : ℝ := a^20/16384

structure UnitChoice (a : ℝ) (n b c d k : ℕ) : Prop where
  pos : 0 < a
  small : a ≤ 1/100
  n1 : 1 ≤ rate a*n
  kb : rate a*n ≤ k
  ku : 5*(k:ℝ)+1 ≤ 11*rate a*n
  bl : a^6/8*n ≤ b
  bu : (b:ℝ) ≤ a^6/4*n
  cl : a^2*n ≤ c
  cu : (c:ℝ) ≤ 2*a^2*n
  dl : 2*a*n ≤ d
  du : (d:ℝ) ≤ 4*a*n

theorem rate_pos (a0 : 0 < a) : 0 < rate a := by unfold rate; positivity

theorem ceil_unit {x : ℝ} (big : 1 ≤ x) : (↑⌈x⌉₊ : ℝ) ≤ 2*x := by
  linarith only [big,Nat.ceil_lt_add_one (show 0 ≤ x by linarith only [big])]

theorem small_powers (pos : 0 < a) (small : a ≤ 1/100) :
    a^20 ≤ a^6 ∧ a^6 ≤ a^4 ∧ a^4 ≤ a^2 ∧ a^2 ≤ a ∧ a^6 ≤ a/10000 := by
  have a1 : a ≤ 1 := by linarith only [small]
  have le (i j : ℕ) (l : i ≤ j) : a^j ≤ a^i :=
    pow_le_pow_of_le_one pos.le a1 l
  refine ⟨le 6 20 (by decide),le 4 6 (by decide),le 2 4 (by decide),
    by simpa using le 1 2 (by decide),?_⟩
  have p : a^2 ≤ (1/100 : ℝ)^2 := pow_le_pow_left₀ pos.le small 2
  linarith only [le 3 6 (by decide),mul_le_mul_of_nonneg_right p pos.le]

theorem choose_units (pos : 0 < a) (small : a ≤ 1/100) (big : 1 ≤ rate a*n) :
    ∃ b c d k, UnitChoice a n b c d k := by
  obtain ⟨p,q,r,s,_⟩ := small_powers pos small
  have bp : 1 ≤ a^6/8*n := big.trans (mul_le_mul_of_nonneg_right
    (by unfold rate; linarith only [p,show 0 ≤ a^6 by positivity]) (Nat.cast_nonneg n))
  have cp : 1 ≤ a^2*n := bp.trans (mul_le_mul_of_nonneg_right
    (by linarith only [q,r,show 0 ≤ a^6 by positivity]) (Nat.cast_nonneg n))
  have dp : 1 ≤ 2*a*n := cp.trans (mul_le_mul_of_nonneg_right
    (by linarith only [pos,s]) (Nat.cast_nonneg n))
  refine ⟨⌈a^6/8*n⌉₊,⌈a^2*n⌉₊,⌈2*a*n⌉₊,⌈rate a*n⌉₊,pos,small,big,
    Nat.le_ceil _,?_,Nat.le_ceil _,?_,Nat.le_ceil _,?_,Nat.le_ceil _,?_⟩
  · linarith only [ceil_unit big,big]
  · linarith only [ceil_unit bp]
  · linarith only [ceil_unit cp]
  · linarith only [ceil_unit dp]

theorem UnitChoice.basic (h : UnitChoice a n b c d k) :
    0 < b ∧ 1000*b ≤ d ∧ d ≤ n ∧ 5*k+1 ≤ b ∧
    (b:ℝ)+(c:ℝ) ≤ 3*a^2*n := by
  obtain ⟨p,q,r,_,z⟩ := small_powers h.pos h.small
  have m : 11*rate a ≤ a^6/8 := by
    unfold rate
    have := h.pos
    linarith only [p,show 0 ≤ a^6 by positivity]
  have ku : 5*(k:ℝ)+1 ≤ b := h.ku.trans
    ((mul_le_mul_of_nonneg_right m (Nat.cast_nonneg n)).trans h.bl)
  have rb : 5*k+1 ≤ b := by exact_mod_cast ku
  refine ⟨by omega,?_,?_,rb,?_⟩
  · have le : 1000*(b:ℝ) ≤ d := by
      linarith only [h.bu,h.dl,mul_le_mul_of_nonneg_right z (Nat.cast_nonneg n),
        mul_nonneg h.pos.le (Nat.cast_nonneg n)]
    exact_mod_cast le
  · have le : (d:ℝ) ≤ n := by
      linarith only [h.du,mul_le_mul_of_nonneg_right h.small (Nat.cast_nonneg n),
        Nat.cast_nonneg (α := ℝ) n]
    exact_mod_cast le
  · linarith only [h.bu,h.cu,mul_le_mul_of_nonneg_right (q.trans r) (Nat.cast_nonneg n),
      mul_nonneg (sq_nonneg a) (Nat.cast_nonneg (α := ℝ) n)]

end Erdos917.Region
