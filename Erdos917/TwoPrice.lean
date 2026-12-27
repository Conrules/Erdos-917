import Erdos917.TwoRows

/-!
# Pricing the residual rectangle

Only the width left after reserving r-m columns occurs in the square.
The price parameters can be chosen separately on every shore.
-/

namespace Erdos917.Accounts
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {a b c : V} {m i q : ℕ}

theorem two_rectangle (s : ShoreData G F a (shore F a b c) m i q)
    (t : AnchorTriple F a b c) (crit : EdgeCritical G 5) (nar : Narrow G F) (le : F ≤ G)
    (A B : ℝ) (ha : 0 ≤ A) (hb : 0 ≤ B) :
    let p := side F a b c m i q
    let l := losses G F a b c m q
    let u : ℝ := (common3 F a b c).card
    0 ≤ 4*A*B*(p.D+l.J-p.demand u (between F a b c) (between F c a b) +
        p.targets*(p.targets-p.m)-p.targets*p.gap+(A-1)*l.f+B*l.g) +
        (A*p.targets+B*(p.gap-p.targets+p.m)-A*B*u)^2 := by
  let M := holes F (shore F a b c) (exterior F a b c) + 2*((shore F a b c).card : ℝ)
  let r := (shore F a b c).card - (q : ℝ)
  have eq : r-reachLoss G F a b c q = (reached G F a b c).card := by
    unfold r reachLoss
    ring
  have fit : reachLoss G F a b c q ≤ r :=
    sub_nonneg.mp (by rw [eq]; exact Nat.cast_nonneg _)
  obtain ⟨f,g⟩ := s.loss_nonneg t crit nar le
  have raw : r*r ≤ M + (m : ℝ)*r := by
    have size : q + m ≤ (shore F a b c).card := s.size
    have out : (↑((shore F a b c).card - q : ℕ) : ℝ) * ↑((shore F a b c).card - q : ℕ) ≤
        holes F (shore F a b c) (exterior F a b c) +
          (m : ℝ) * ↑((shore F a b c).card - q : ℕ) + 2 * (shore F a b c).card := by
      exact_mod_cast s.outside
    rw [Nat.cast_sub (show q ≤ (shore F a b c).card by omega)] at out
    unfold M r
    linarith only [out]
  have prod : (r-reachLoss G F a b c q) *
      (cost F 4 a - (shore F a b c).card - r + m - serviceLoss G F a b c m) ≤
      M-r*(r-m) := by
    have both := s.two_payment t crit nar le
    dsimp only at both
    unfold r M
    linarith only [both]
  have e := rectangle_price (u := ((common3 F a b c).card : ℝ)) (Nat.cast_nonneg _)
    ha hb f g fit (show 0 ≤ M-r*(r-m) by linarith only [raw]) prod
  have pay := s.reach_estimate le (M := M) le_rfl
  simp only [losses,side,between,Side.gap,Side.targets,Side.demand]
  rw [holes_reverse F (shore F c a b),shore_swap F a c b]
  unfold r at e
  linarith only [e,mul_le_mul_of_nonneg_left pay (show 0 ≤ 4*A*B by positivity)]

end Erdos917.Accounts
