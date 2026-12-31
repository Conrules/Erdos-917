import Erdos917.ProfileExpense
import Erdos917.ProfileRare

/-!
# A simultaneous choice of the two error allowances
-/

namespace Erdos917.Profile
open Finset
open scoped Classical

open SimpleGraph Region

variable {V : Type*} {G : SimpleGraph V}
  {A B C O U W R L P Q X Y X₀ Y₀ : Finset V} {u v x y z p a b : V}
  {r k h s n d α μ : ℕ} {q θ β δ E τ η : ℝ}
  {w : V} {F : V → V → V → Fin 5} {f : V → Fin 5}

/-- Numerical conditions for the sampling and the two averaged paths.
Only n and the desired relative margin enter the choices of k and s. -/
structure PathScale (η : ℝ) (n k s : ℕ) : Prop where
  pos : 0 < η
  small : η ≤ 1
  many : 1024 ≤ η^4*n
  kl : η^4/1024*n ≤ k
  ku : (k:ℝ) ≤ 2*(η^4/1024*n)
  sl : η^3/16*n^2 ≤ s
  su : (s:ℝ) ≤ 2*(η^3/16*n^2)

theorem path_scale (pos : 0 < η) (small : η ≤ 1) (many : 1024 ≤ η^4*n) :
    ∃ k s, PathScale η n k s := by
  have nn : 1 ≤ (n:ℝ) := by
    have np : 0 < (n:ℝ) := by
      by_contra! h
      linarith only [many,mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ η^4 by positivity) h]
    exact_mod_cast (show 1 ≤ n from Nat.cast_pos.mp np)
  have kk : 1 ≤ η^4/1024*n := by linarith only [many]
  have ss : 1 ≤ η^3/16*n^2 := by
    have lo := mul_le_mul_of_nonneg_left (small.trans nn) (show 0 ≤ η^3*(n:ℝ) by positivity)
    linarith only [many,lo]
  have upper (z : ℝ) (z1 : 1 ≤ z) : (⌈z⌉₊:ℝ) ≤ 2*z := by
    linarith only [z1,Nat.ceil_lt_add_one (zero_le_one.trans z1)]
  exact ⟨_,_,pos,small,many,Nat.le_ceil _,upper _ kk,Nat.le_ceil _,upper _ ss⟩

theorem PathScale.num_pos (h : PathScale η n k s) : 0 < (n:ℝ) := by
  have p := h.pos
  by_contra! a
  linarith only [h.many,mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ η^4 by positivity) a]

theorem PathScale.first_margin (h : PathScale η n k s) (room : η*n ≤ r) :
    5*k+1 ≤ r := by
  have p := h.pos
  have low := pow_le_pow_of_le_one p.le h.small (show 1 ≤ 4 by decide)
  rw [pow_one] at low
  have cmp : 5*(k:ℝ)+1 ≤ r := by
    linarith only [room,h.ku,h.many,mul_le_mul_of_nonneg_right low h.num_pos.le]
  exact_mod_cast cmp

theorem PathScale.loss (h : PathScale η n k s) (e : d*(s+1) ≤ n^2*(2*(5*k+1)+2)) :
    (d:ℝ) ≤ η*n := by
  have hi : (d:ℝ)*(s+1) ≤ (n:ℝ)^2*(2*(5*(k:ℝ)+1)+2) := by exact_mod_cast e
  have p := h.pos
  have n0 := h.num_pos
  have r : 2*(5*(k:ℝ)+1)+2 ≤ η^4/16*n := by linarith only [h.ku,h.many]
  have lo := mul_le_mul_of_nonneg_left h.sl (Nat.cast_nonneg (α := ℝ) d)
  apply le_of_mul_le_mul_right _ (show 0 < η^3/16*(n:ℝ)^2 by positivity)
  linarith only [lo,hi,Nat.cast_nonneg (α := ℝ) d,
    mul_le_mul_of_nonneg_left r (show 0 ≤ (n:ℝ)^2 by positivity)]

theorem PathScale.errors (h : PathScale η n k s) (room : η*n ≤ r)
    (ex : (d:ℝ) ≤ η^4/1024*n^2) :
    2*d+4*s ≤ r*r ∧ (2*d+4*s)*n ≤ r*r*r := by
  have p := h.pos
  have nn := h.num_pos
  have u : 2*(d:ℝ)+4*s ≤ η^3*n^2 := by
    have z := mul_le_mul_of_nonneg_left h.small (show 0 ≤ η^3*(n:ℝ)^2 by positivity)
    linarith only [ex,h.su,z,show 0 ≤ η^3*(n:ℝ)^2 by positivity]
  have v : 2*(d:ℝ)+4*s ≤ (r:ℝ)*r := by
    have z := mul_le_mul_of_nonneg_left h.small (show 0 ≤ η^2*(n:ℝ)^2 by positivity)
    linarith only [z,u,pow_le_pow_left₀ (by positivity) room 2]
  have w : (2*(d:ℝ)+4*s)*n ≤ (r:ℝ)*r*r := by
    linarith only [mul_le_mul_of_nonneg_right u nn.le,pow_le_pow_left₀ (by positivity) room 3]
  exact ⟨by exact_mod_cast v,by exact_mod_cast w⟩

end Erdos917.Profile
