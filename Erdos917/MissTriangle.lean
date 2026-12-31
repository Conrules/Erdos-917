import Erdos917.MissSquare

/-!
# Two estimates for a triangle and all its common neighbors
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {a b c x z : V} {P : ℝ} {A r : ℝ}

theorem AnchorTriple.volume_square (t : AnchorTriple F a b c) (crit : EdgeCritical G 5)
    (pair : Coupled G F) (le : F ≤ G) (hp : ∀ z ∈ missesThree F a b c, P ≤ cost F 4 z)
    (lower : A ≤ 5 * ((Fintype.card V : ℝ) + 2) - 3 * (cost F 4 a + cost F 4 b + cost F 4 c))
    (shift : 5 * A + (common3 F a b c).card -
      3 * (9 * ((Fintype.card V : ℝ) + 2) - 5 * (cost F 4 a + cost F 4 b + cost F 4 c) -
        P) ≤ r) :
    20 * ((common3 F a b c).card : ℝ) * A ≤
      60 * (hiddenReserve F a b c P + ∑ x ∈ common3 F a b c, cost F 4 x) + r ^ 2 := by
  rw [show (60 : ℝ) = 20 * 3 by norm_num]
  refine reserve_sum (common3 F a b c) (cost F 4)
    (fun x => ((terminals G F (fourAt a b c x)).card : ℝ)) (by norm_num)
    (hiddenReserve_nonneg hp) ?_ (fun x hx => t.terminal_reserve crit pair le hp hx) shift
  intro x hx
  linarith only [lower,t.terminal_volume crit pair le hx]

theorem AnchorTriple.reach_square (t : AnchorTriple F a b c) (crit : EdgeCritical G 5)
    (pair : Coupled G F) (le : F ≤ G) (hp : ∀ z ∈ missesThree F a b c, P ≤ cost F 4 z) (q₁ q₂ q₃ : ℕ)
    (lower : A ≤ 7 * ((Fintype.card V : ℝ) + 2) + (common3 F a b c).card + (q₁+q₂+q₃ : ℝ) +
      (reachLoss G F a b c q₁ + reachLoss G F b c a q₂ + reachLoss G F c a b q₃) -
      4 * (cost F 4 a + cost F 4 b + cost F 4 c) - ((missesThree F a b c).card + 5 : ℝ))
    (shift : 5 * A + (common3 F a b c).card -
      5 * (9 * ((Fintype.card V : ℝ) + 2) - 5 * (cost F 4 a + cost F 4 b + cost F 4 c) -
        P) ≤ r) :
    20 * ((common3 F a b c).card : ℝ) * A ≤
      100 * (hiddenReserve F a b c P + ∑ x ∈ common3 F a b c, cost F 4 x) + r ^ 2 := by
  rw [show (100 : ℝ) = 20 * 5 by norm_num]
  refine reserve_sum (common3 F a b c) (cost F 4)
    (fun x => ((terminals G F (fourAt a b c x)).card : ℝ)) (by norm_num)
    (hiddenReserve_nonneg hp) ?_ (fun x hx => t.terminal_reserve crit pair le hp hx) shift
  intro x hx
  linarith only [lower,t.terminal_reach crit pair le q₁ q₂ q₃ hx]


end Erdos917
