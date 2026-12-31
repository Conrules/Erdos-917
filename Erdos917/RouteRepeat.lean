import Erdos917.RouteChoose

/-!
# Paying for repetitions between two sets of representatives
-/

namespace Erdos917.ColumnElim
open Finset Module Submodule
open scoped Classical

variable {X Y I J : Type*}
  {N : Y → Finset X} {Q : J → Finset Y} {U : Finset X}
  {a : X → ℝ} {t r : ℕ} {k : ℝ}

variable {s u : Spokes X t} {b : ℝ}

def Spokes.hits (s : Spokes X t) (x : X) : Prop := ∃ z, s.allRows z = x

def Overlap (s u : Spokes X t) : Prop := ∃ x, s.hits x ∧ u.hits x

noncomputable def visitCost (s : Spokes X t) (b : ℝ) (x : X) :=
  ∑ z, if s.allRows z = x then b else (0:ℝ)

noncomputable def repeatCost (s u : Spokes X t) (b : ℝ) :=
  ∑ z, visitCost s b (u.allRows z)

theorem visit_nonneg (hb : 0 ≤ b) (s : Spokes X t) (x : X) : 0 ≤ visitCost s b x := by
  apply sum_nonneg
  intro z _
  split <;> simp [hb]

theorem repeat_nonneg (hb : 0 ≤ b) (s u : Spokes X t) : 0 ≤ repeatCost s u b :=
  sum_nonneg fun _ _ => visit_nonneg hb _ _

theorem Overlap.price (h : Overlap s u) (hb : 0 ≤ b) :
    b ≤ repeatCost s u b := by
  obtain ⟨x,⟨i,hi⟩,⟨j,hj⟩⟩ := h
  apply le_trans _ (single_le_sum (f := fun z => visitCost s b (u.allRows z))
    (fun _ _ => visit_nonneg hb _ _) (mem_univ j))
  rw [hj]
  apply le_trans _ (single_le_sum (f := fun z => if s.allRows z = x then b else (0:ℝ))
    (fun z _ => by split <;> simp [hb]) (mem_univ i))
  rw [if_pos hi]

variable [Fintype X]

theorem visits_mean (s : Spokes X t) (a : X → ℝ) (b : ℝ) :
    meanAt a (visitCost s b) = b * ∑ z, a (s.allRows z) := by
  unfold meanAt visitCost
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro z _
  simp [mul_ite,mul_comm]

theorem Law.choose_pair [Fintype Y] (p : Law U a)
    (N : Y → Finset X) (w : X → X → ℝ) (k b : ℝ) (t : ℕ) :
    ∃ s u : Spokes X t, s.inPart U ∧ u.inPart U ∧
      s.fee N w k + u.fee N w k + repeatCost s u b ≤
        2 * drawFee N a w k t + (↑(t+1 : ℕ):ℝ)^2*b*meanAt a a := by
  let l := (↑(t+1 : ℕ):ℝ)
  obtain ⟨s,hs,e⟩ := p.choose_star N w k t (fun x => l*b*a x)
  rw [meanAt_mul,← mul_sum] at e
  obtain ⟨u,hu,f⟩ := p.choose_star N w k t (visitCost s b)
  rw [visits_mean] at f
  refine ⟨s,u,hs,hu,?_⟩
  unfold repeatCost
  unfold l at e
  linarith only [e,f]


end Erdos917.ColumnElim
