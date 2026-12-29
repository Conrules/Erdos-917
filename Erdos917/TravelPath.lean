import Erdos917.FitLocalCount

/-!
# Composing sparse relations modulo a common row space
-/

namespace Erdos917.TraceFit.Travel
open Finset SimpleGraph
open scoped Classical


variable {C R : Type*} [Fintype C] [Fintype R] {U : R → C → ℚ}
  {step : ℕ → C → C → Prop} {t : ℕ}

def Walk (step : ℕ → C → C → Prop) (c : C) : ℕ → C → Prop
  | 0, b => c = b
  | n+1, b => ∃ w, Walk step c n w ∧ step n w b

/-- Modulo the row space, any point mass can be moved to a
linear combination of points which the relation allows. -/
def Move (U : R → C → ℚ) (E : C → C → Prop) : Prop :=
  ∀ c, ∃ a, ∀ b, ¬E c b → value U a b = if c = b then 1 else 0

theorem advance (h : Move U (fun c => Walk step c t)) (s : Move U (step t)) :
    Move U (fun c => Walk step c (t+1)) := by
  intro c
  obtain ⟨a,ha⟩ := h c
  choose f hf using s
  let g (w : C) := (if c = w then 1 else 0) - value U a w
  refine ⟨fun r => a r + ∑ w, g w * f w r,fun b bad => ?_⟩
  have eq (w : C) :
      g w * value U (f w) b = g w * (if w = b then 1 else 0) := by
    by_cases p : Walk step c t w
    · rw [hf w b (fun e => bad ⟨w,p,e⟩)]
    simp [g,ha w p]
  have ev : value U (fun r => a r + ∑ w, g w * f w r) b =
      value U a b + value U (fun r => ∑ w, g w * f w r) b := by
    simp only [value,add_mul,sum_add_distrib]
  rw [ev,value_combination U g f]
  simp_rw [eq]
  simp [g]

theorem compose (h : ∀ j < t, Move U (step j)) :
    Move U (fun c => Walk step c t) := by
  induction t with
  | zero =>
    exact fun c => ⟨fun _ => 0,fun b hb => by simp [value,show c ≠ b from hb]⟩
  | succ n ih =>
    exact advance (ih fun i hi => h i (Nat.lt_succ_of_lt hi)) (h n (Nat.lt_succ_self _))

end Erdos917.TraceFit.Travel
