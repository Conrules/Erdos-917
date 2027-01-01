import Erdos917.ProfileAllContacts

/-!
# Choosing the path length and numerical margins before seeing the core
-/

namespace Erdos917.Profile
open Finset
open scoped Classical

open SimpleGraph Region

variable {V : Type*} {G : SimpleGraph V}
  {A B C O U W R L T : Finset V} {u v x y z p b : V}
  {r k d i j ℓ t h n : ℕ} {q β : ℝ} {w : ℕ → V} {f : V → Fin 5}
  {α κ ν : ℕ} {Ω : ℝ}
  {δ η ε : ℝ} {μ e : ℕ}

/-- A single choice of constants depending on the given relative
degree margin and a desired error tolerance. -/
structure Space (δ ε η : ℝ) (k h : ℕ) : Prop where
  pos : 0 < η
  le : η ≤ 1
  small : 4*η ≤ ε
  width : 4*η ≤ δ
  steps : 2 ≤ k*δ
  slack : 4 ≤ h*δ
  one : 1 ≤ h
  tests : (↑(k+3:ℕ):ℝ)*η ≤ 1
  size : 4*η*(h:ℝ)^k ≤ δ^2

theorem choose_space (dpos : 0 < δ) (epos : 0 < ε) :
    ∃ η : ℝ, ∃ k h : ℕ, Space δ ε η k h := by
  obtain ⟨k,kk⟩ := exists_nat_gt (2/δ)
  obtain ⟨h,hh⟩ := exists_nat_gt (4/δ)
  have hp : 0 < (h:ℝ) := (by positivity : (0:ℝ) < 4/δ).trans hh
  let η := min 1 (min (ε/4) (min (δ/4) (min (1/↑(k+3:ℕ)) (δ^2/(4*(h:ℝ)^k)))))
  have hi : 0 < η := by unfold η; positivity
  have parts : η ≤ 1 ∧ η ≤ ε/4 ∧ η ≤ δ/4 ∧ η ≤ 1/↑(k+3:ℕ) ∧
      η ≤ δ^2/(4*(h:ℝ)^k) := by
    simp only [← le_min_iff]
    exact le_refl η
  obtain ⟨one,small,width,test,sz⟩ := parts
  refine ⟨η,k,h,hi,one,by linarith only [small],by linarith only [width],
    ((div_lt_iff₀ dpos).mp kk).le,((div_lt_iff₀ dpos).mp hh).le,
    Nat.cast_pos.mp hp,?_,?_⟩
  · rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).mp test
  · linarith only [(le_div_iff₀ (by positivity)).mp sz]

theorem Space.room (sp : Space δ ε η k h) (one : 1 ≤ η*n)
    (margin : δ*n ≤ (e:ℝ)) (size : δ*n ≤ A.card*q)
    (bound : (B ∪ C).card ≤ n) :
    ∃ r t : ℕ, η*n ≤ r ∧ (r:ℝ) ≤ 2*η*n ∧ r+t = e ∧ r ≤ t ∧
      2*((B ∪ C).card:ℝ) ≤ k*(A.card*q) ∧ 2*(B ∪ C).card ≤ h*t ∧
      ((B ∪ C).card:ℝ)*↑(2*r*h^k) ≤ (A.card*q)^2 := by
  let r := ⌈η*(n:ℝ)⌉₊
  have lo : η*n ≤ (r:ℝ) := Nat.le_ceil _
  have hi : (r:ℝ) ≤ 2*η*n := by
    linarith only [one,Nat.ceil_lt_add_one (zero_le_one.trans one)]
  have ne := Nat.cast_nonneg (α := ℝ) n
  have dp : 0 < δ := by linarith only [sp.pos,sp.width]
  have twice : 2*(r:ℝ) ≤ δ*n := by
    linarith only [hi,mul_le_mul_of_nonneg_right sp.width ne]
  have le : 2*r ≤ e := by exact_mod_cast (twice.trans margin)
  let t := e-r
  have total : (r:ℝ)+t = e := by exact_mod_cast (show r+t = e by unfold t; omega)
  have low : δ*n ≤ 2*(t:ℝ) := by linarith only [total,twice,margin]
  have up : ((B ∪ C).card:ℝ) ≤ n := Nat.cast_le.mpr bound
  refine ⟨r,t,lo,hi,by unfold t; omega,by unfold t; omega,?_,?_,?_⟩
  · linarith only [up,mul_le_mul_of_nonneg_right sp.steps ne,
      mul_le_mul_of_nonneg_left size (Nat.cast_nonneg (α := ℝ) k)]
  · have a : 2*((B ∪ C).card:ℝ) ≤ h*(t:ℝ) := by
      linarith only [up,mul_le_mul_of_nonneg_right sp.slack ne,
        mul_le_mul_of_nonneg_left low (Nat.cast_nonneg (α := ℝ) h)]
    exact_mod_cast a
  · push_cast
    apply le_trans _ (pow_le_pow_left₀ (mul_nonneg dp.le ne) size 2)
    apply le_trans (mul_le_mul_of_nonneg_right up (by positivity))
    linarith only [mul_le_mul_of_nonneg_right sp.size (sq_nonneg (n:ℝ)),
      mul_le_mul_of_nonneg_right hi (show 0 ≤ (n:ℝ)*(h:ℝ)^k by positivity)]

end Erdos917.Profile
