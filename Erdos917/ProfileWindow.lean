import Erdos917.ProfileIntegers

/-!
# Intervals for the two parameters of a three-part core
-/

namespace Erdos917.Profile
open Finset
open scoped Classical

structure Window where
  lo : ℕ
  hi : ℕ
  bot : ℕ
  top : ℕ

def Window.left (r : Window) (W : ℕ) : Frame :=
  ⟨r.hi,W,r.hi+r.top,r.lo,r.top-r.lo,base+r.lo-r.top⟩

def Window.right (r : Window) (W : ℕ) : Frame :=
  ⟨r.hi,W,min base (base+r.hi-r.bot),r.lo,base-r.bot-r.lo,r.lo+r.bot⟩

structure Window.Contains (r : Window) (q θ : ℝ) : Prop where
  lo : (r.lo:ℝ) ≤ base*q
  hi : (base:ℝ)*q ≤ r.hi
  bot : (r.bot:ℝ) ≤ base*θ
  top : (base:ℝ)*θ ≤ r.top

/-- Assume the core occupies at least 79 percent. The parameter w is
the external mass divided by the size of the largest part. -/
structure Range (q θ w : ℝ) : Prop where
  q0 : 0 < q
  band : q ≤ θ
  half : θ ≤ 1/2
  w0 : 0 ≤ w
  upper : 79*w ≤ 42*(1+q)

variable {q θ w : ℝ} {r : Window} {W : ℕ}

theorem Range.enclose (z : Range q θ w) :
    Window.Contains ⟨0,base/2,0,base/2⟩ q θ := by
  have h := z.q0
  have i := z.band
  have t := z.half
  constructor <;> norm_num [base] <;> linarith

theorem Window.Contains.outside (h : r.Contains q θ) (z : Range q θ w)
    (bw : 42*(base+r.hi) ≤ 79*W) : w ≤ toMass W := by
  have hu := mul_le_mul_of_nonneg_left z.upper base_pos.le
  have h1 : (42:ℝ)*(base+(r.hi:ℝ)) ≤ 79*W := by exact_mod_cast bw
  apply (le_div_iff₀ base_pos).mpr
  linarith only [hu,h.hi,h1]

theorem Window.Contains.first (h : r.Contains q θ) (z : Range q θ w)
    (hi : r.hi ≤ base/2) (bt : r.top ≤ base/2)
    (bw : 42*(base+r.hi) ≤ 79*W) : Inside (r.left W) q θ w := by
  have le : r.lo ≤ r.top := by
    exact_mod_cast h.lo.trans ((mul_le_mul_of_nonneg_left z.band base_pos.le).trans h.top)
  have b : r.top ≤ base := bt.trans (Nat.div_le_self _ _)
  refine ⟨z.q0.le,z.q0.le.trans z.band,z.w0,?_,hi,h.outside z bw,?_,?_,?_,?_⟩
  · exact (le_div_iff₀' base_pos).mpr h.hi
  · apply (le_div_iff₀' base_pos).mpr
    simp only [Window.left,Nat.cast_add]
    linarith only [h.hi,h.top]
  · apply (div_le_iff₀' base_pos).mpr
    simp only [Window.left,Nat.cast_sub (b.trans (Nat.le_add_right _ _)),Nat.cast_add]
    linarith only [h.lo,h.top]
  · exact (div_le_iff₀' base_pos).mpr h.lo
  · simpa only [Window.left,Nat.sub_add_cancel le] using
      (show θ ≤ toMass r.top from (le_div_iff₀' base_pos).mpr h.top)

theorem Window.Contains.second (h : r.Contains q θ) (z : Range q θ w)
    (hi : r.hi ≤ base/2) (bt : r.bot ≤ base/2)
    (bw : 42*(base+r.hi) ≤ 79*W) : Inside (r.right W) q (1-θ) w := by
  have l : r.lo ≤ r.hi := by exact_mod_cast h.lo.trans h.hi
  have b : r.bot ≤ base := bt.trans (Nat.div_le_self _ _)
  have ll : r.lo ≤ base-r.bot := by omega
  refine ⟨z.q0.le,by linarith only [z.half],z.w0,?_,hi,h.outside z bw,?_,?_,?_,?_⟩
  · exact (le_div_iff₀' base_pos).mpr h.hi
  · apply (le_div_iff₀' base_pos).mpr
    simp only [Window.right,Nat.cast_min,Nat.cast_sub (b.trans (Nat.le_add_right _ _)),
      Nat.cast_add]
    apply le_min
    · have k := mul_le_mul_of_nonneg_left z.band base_pos.le
      linarith only [k]
    · linarith only [h.hi,h.bot]
  · apply (div_le_iff₀' base_pos).mpr
    simp only [Window.right,Nat.cast_add]
    linarith only [h.lo,h.bot]
  · exact (div_le_iff₀' base_pos).mpr h.lo
  · apply (le_div_iff₀' base_pos).mpr
    simp only [Window.right,Nat.sub_add_cancel ll,Nat.cast_sub b]
    linarith only [h.bot]

end Erdos917.Profile
