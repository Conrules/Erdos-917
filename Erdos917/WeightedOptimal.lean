import Erdos917.WeightedDemand

/-!
# Choosing the best parameter in the weighted demand bound
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {T H s q l c g m p z : ℝ}

/-- This includes the case in which every position has been paid for.
No positivity assumption on T is needed. -/
theorem RowShare.optimize_demand (share : RowShare T H s q) (pos : 0 < s)
    (row : ∀ t : ℝ, l ≤ (1-t)^2*H+(s-q)*(t^2*T+c-g+m)+s*p+(s-q+z)*q) :
    l+q^2+H*(q/s) ≤ H+(s-q)*(c-g+m)+s*p+(s+z)*q := by
  let t := q/s
  have eq : s*t = q := mul_div_cancel₀ q pos.ne'
  have E : (s-q)*t*T = (1-t)*H := by
    rcases share.full with full|⟨_,paid⟩
    · have one : t = 1 := by unfold t; rw [full,div_self pos.ne']
      rw [one,full]
      ring
    have amount : T*q = H := le_antisymm share.paid paid
    rw [← amount]
    linarith only [congrArg (fun r => r*T) eq]
  change l+q^2+H*t ≤ _
  linarith only [row t,congrArg (fun r => r*t) E]

end Erdos917
