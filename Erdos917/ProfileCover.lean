import Erdos917.ProfileCert

/-!
# Joining interval certificates without discarding boundary points
-/

namespace Erdos917.Profile
open Finset
open scoped Classical

def Covered (r : Window) : Prop :=
  ∀ q θ : ℝ, q ≤ θ → r.Contains q θ →
    ∃ (s : Window) (C : Certificate), s.Contains q θ ∧ Certificate.check s C

theorem checked {r : Window} (C : Certificate) (pass : Certificate.check r C) :
    Covered r := by
  intro _ _ _ h
  exact ⟨r,C,h,pass⟩

theorem split_q {l h b t : ℕ} (n : ℕ)
    (left : Covered ⟨l,n,b,t⟩) (right : Covered ⟨n,h,max b n,t⟩) :
    Covered ⟨l,h,b,t⟩ := by
  intro q θ low k
  rcases le_total ((base:ℝ)*q) (n:ℝ) with lo|hi
  · exact left q θ low ⟨k.lo,lo,k.bot,k.top⟩
  have up : (↑(max b n):ℝ) ≤ base*θ := by
    rw [Nat.cast_max]
    exact max_le k.bot (hi.trans (mul_le_mul_of_nonneg_left low base_pos.le))
  exact right q θ low ⟨hi,k.hi,up,k.top⟩

theorem split_theta {l h b t : ℕ} (n : ℕ)
    (left : Covered ⟨l,h,b,n⟩) (right : Covered ⟨l,h,n,t⟩) :
    Covered ⟨l,h,b,t⟩ := by
  intro q θ low k
  rcases le_total ((base:ℝ)*θ) (n:ℝ) with lo|hi
  · exact left q θ low ⟨k.lo,k.hi,k.bot,lo⟩
  · exact right q θ low ⟨k.lo,k.hi,hi,k.top⟩

variable {X Y : Type*} [Fintype X] [Fintype Y]
  {p u : X → ℝ} {m v : Y → ℝ} {seen : Y → Prop} {q θ w : ℝ}
  {r : Window} {C : Certificate}

/-- The two moment bounds force the total normalized deficit over
the two smaller parts to exceed one if the core occupies at least 79%. -/
theorem joint_floor (cover : Covered ⟨0,base/2,0,base/2⟩) (z : Range q θ w)
    (left : Fits q θ w p u (fun _ => True))
    (right : Fits q (1-θ) w m v seen) (missing : ∀ y, ¬seen y → θ ≤ q*v y) :
    1 < (∑ x, p x*u x) + (∑ y, m y*v y) := by
  obtain ⟨s,A,h,ok⟩ := cover q θ z.band z.enclose
  exact certificate_bound z h left right missing ok

end Erdos917.Profile
