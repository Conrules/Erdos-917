import Erdos917.ProfileWindow
import Erdos917.ProfileSheet

/-!
# Checking the two lists of coefficients in one parameter window
-/

namespace Erdos917.Profile
open Finset
open scoped Classical

structure Certificate where
  W : ℕ
  B : ℕ
  first : List Mix
  C : ℕ
  second : List Mix

def Certificate.check (r : Window) (H : Certificate) : Bool :=
  let f := r.left H.W
  let g := r.right H.W
  decide (r.hi ≤ base/2 ∧ r.bot ≤ base/2 ∧ r.top ≤ base/2 ∧
    42*(base+r.hi) ≤ 79*H.W ∧ (H.C ≤ scale ∨ H.C*r.hi ≤ scale*r.bot)) &&
  (f.ok H.B H.first && g.ok H.C H.second &&
    decide (base*(scale+f.bill H.first+g.bill H.second) < H.B*f.s + H.C*g.s))

variable {X Y : Type*} [Fintype X] [Fintype Y]
  {p u : X → ℝ} {m v : Y → ℝ} {seen : Y → Prop} {q θ w : ℝ}
  {r : Window} {C : Certificate}

theorem hidden_cap (z : Range q θ w) (h : r.Contains q θ)
    {x : ℝ} {d : ℕ} (sx : θ ≤ q*x)
    (cap : d ≤ scale ∨ d*r.hi ≤ scale*r.bot) : (d:ℝ) ≤ scale*x := by
  have sc : 0 ≤ (scale:ℝ) := Nat.cast_nonneg _
  rcases cap with short|wide
  · have x1 : 1 ≤ x := by
      apply le_of_mul_le_mul_left _ z.q0
      simpa using z.band.trans sx
    have k : (d:ℝ) ≤ scale := by exact_mod_cast short
    exact k.trans (le_mul_of_one_le_right sc x1)
  · have a : (d:ℝ)*r.hi ≤ scale*(r.bot:ℝ) := by exact_mod_cast wide
    have b := mul_le_mul_of_nonneg_left h.hi (Nat.cast_nonneg d)
    have c := mul_le_mul_of_nonneg_left h.bot sc
    have e := mul_le_mul_of_nonneg_left sx (mul_nonneg sc base_pos.le)
    apply le_of_mul_le_mul_right _ (mul_pos base_pos z.q0)
    linarith only [a,b,c,e]

theorem certificate_end (f g : Frame) (b c j k : ℕ) {a d : ℝ}
    (test : base*(scale+j+k) < b*f.s+c*g.s)
    (h1 : (b:ℝ)*toMass f.s ≤ scale*a+j)
    (h2 : (c:ℝ)*toMass g.s ≤ scale*d+k) : 1 < a+d := by
  have t : (base:ℝ)*(scale+(j:ℝ)+k) < b*(f.s:ℝ)+c*(g.s:ℝ) := by exact_mod_cast test
  unfold toMass at h1 h2
  rw [← mul_div_assoc,div_le_iff₀ base_pos] at h1 h2
  have nz : 0 < (scale:ℝ) := by exact_mod_cast scale_pos
  apply lt_of_mul_lt_mul_left _ (mul_nonneg base_pos.le nz.le)
  linarith only [h1,h2,t]

theorem certificate_bound (z : Range q θ w) (h : r.Contains q θ)
    (left : Fits q θ w p u (fun _ => True))
    (right : Fits q (1-θ) w m v seen) (missing : ∀ y, ¬seen y → θ ≤ q*v y)
    (check : Certificate.check r C) :
    1 < (∑ x, p x*u x) + (∑ y, m y*v y) := by
  simp only [Certificate.check,Bool.and_eq_true,decide_eq_true_eq] at check
  obtain ⟨⟨hi,bot,top,bw,cap⟩,⟨c1,c2⟩,endTest⟩ := check
  have fee1 := sheet_bound left (h.first z hi top bw) c1 (by simp)
  have fee2 := sheet_bound right (h.second z hi bot bw) c2
    (fun y hy => hidden_cap z h (missing y hy) cap)
  exact certificate_end (r.left C.W) (r.right C.W) C.B C.C _ _ endTest fee1 fee2

end Erdos917.Profile
