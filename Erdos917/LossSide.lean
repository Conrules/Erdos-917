import Erdos917.RectanglePrice
import Erdos917.ContactTransfer

/-!
# Internal arcs, unused reach and excess services on one shore

The last two coordinates are multiplied by the size of the common
neighborhood. This lets us state a family of quadratic inequalities
without dividing by that size.
-/

namespace Erdos917.Accounts
open SimpleGraph Finset
open scoped Classical

structure Loss where
  J : ℝ
  f : ℝ
  g : ℝ

noncomputable def Side.gap (s : Side) := s.c - s.y
noncomputable def Side.targets (s : Side) := s.y - s.q

structure WithLoss (s : Side) (l : Loss) (n S u p q w : ℝ) : Prop where
  J0 : 0 ≤ l.J
  f0 : 0 ≤ l.f
  g0 : 0 ≤ l.g
  f1 : l.f ≤ u*s.targets
  g1 : l.g ≤ u*(s.gap+s.m)
  upper : l.J ≤ s.D+s.m*s.c
  lower : s.demand u p q + l.f ≤ s.D+l.J
  privateBound : ∀ r : ℝ, 0 ≤ r →
    2*r*l.J ≤ 2*r*s.m*(s.m+s.gap) + r^2*s.m^2 + (s.m+s.gap)^2 + 4*s.D
  matchingBound : ∀ r : ℝ, 0 ≤ r →
    2*r*l.J ≤ 2*r*s.m*(2*s.m+s.gap) + r^2*s.m^2 + s.gap^2 + 4*(s.D-s.m*w)
  rectangle : ∀ A B : ℝ, 0 ≤ A → 0 ≤ B →
    0 ≤ 4*A*B*(s.D+l.J-s.demand u p q+s.targets*(s.targets-s.m)-s.targets*s.gap +
        (A-1)*l.f+B*l.g) + (A*s.targets+B*s.gap-A*B*u)^2
  rate : 0 < s.margin n S → 2*s.margin n S*l.J ≤ (6*s.c+s.margin n S)*s.D

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {a b c : V}
    {m i q : ℕ}

noncomputable def losses (G F : SimpleGraph V) (a b c : V) (m q : ℕ) : Loss where
  J := shoreArcs F (shore F a b c)
  f := (common3 F a b c).card * reachLoss G F a b c q
  g := (common3 F a b c).card * serviceLoss G F a b c m

omit [Fintype V] in
theorem arcs_nonneg (F : SimpleGraph V) (A : Finset V) : 0 ≤ shoreArcs F A := by
  unfold shoreArcs
  split_ifs
  · rw [← internal_degree_sum]
    exact sum_nonneg fun _ _ => Nat.cast_nonneg _
  exact le_refl _

theorem loss_bounds (s : ShoreData G F a (shore F a b c) m i q)
    (t : AnchorTriple F a b c) (crit : EdgeCritical G 5) (nar : Narrow G F) (le : F ≤ G) :
    let p := side F a b c m i q
    let l := losses G F a b c m q
    let u : ℝ := (common3 F a b c).card
    0 ≤ l.J ∧ 0 ≤ l.f ∧ 0 ≤ l.g ∧ l.f ≤ u*p.targets ∧ l.g ≤ u*(p.gap+p.m) := by
  obtain ⟨f,g⟩ := s.loss_nonneg t crit nar le
  simp only [losses,Side.targets,Side.gap,side]
  refine ⟨arcs_nonneg _ _,by positivity,by positivity,?_,?_⟩
  · apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    exact sub_le_self _ (Nat.cast_nonneg _)
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  linarith only [serviceLoss_eq G F a b c m,Nat.cast_nonneg (α := ℝ) (reached G F a b c).card,
    Nat.cast_nonneg (α := ℝ) (idle G F a b c).card]

theorem loss_lower (s : ShoreData G F a (shore F a b c) m i q) (le : F ≤ G) :
    let p := side F a b c m i q
    let l := losses G F a b c m q
    p.demand (common3 F a b c).card (between F a b c) (between F c a b) + l.f ≤ p.D+l.J := by
  let A := shore F a b c
  have out : ((A.card - q : ℕ) : ℝ) * (↑(A.card - q : ℕ) : ℝ) ≤
      holes F A (exterior F a b c) + (m : ℝ) * ↑(A.card - q : ℕ) + 2 * A.card := by
    exact_mod_cast s.outside
  have size : q + m ≤ A.card := s.size
  rw [Nat.cast_sub (show q ≤ A.card by omega)] at out
  have pay := s.reach_estimate le (M := (A.card-(q : ℝ))*(A.card-(q : ℝ)-m))
    (by unfold A at out ⊢; linarith only [out])
  simp only [Side.demand,side,losses,between]
  rw [holes_reverse F (shore F c a b),shore_swap F a c b]
  unfold A at pay
  linarith only [pay]

theorem loss_rectangle (s : ShoreData G F a (shore F a b c) m i q)
    (t : AnchorTriple F a b c) (crit : EdgeCritical G 5) (nar : Narrow G F) (le : F ≤ G)
    (A B : ℝ) (ha : 0 ≤ A) (hb : 0 ≤ B) :
    let p := side F a b c m i q
    let l := losses G F a b c m q
    let u : ℝ := (common3 F a b c).card
    0 ≤ 4*A*B*(p.D+l.J-p.demand u (between F a b c) (between F c a b) +
        p.targets*(p.targets-p.m)-p.targets*p.gap+(A-1)*l.f+B*l.g) +
        (A*p.targets+B*p.gap-A*B*u)^2 := by
  let M := holes F (shore F a b c) (exterior F a b c) + 2*((shore F a b c).card : ℝ)
  let r := (shore F a b c).card - (q : ℝ)
  have eq : r-reachLoss G F a b c q = (reached G F a b c).card := by
    unfold r reachLoss
    ring
  have fit : reachLoss G F a b c q ≤ r :=
    sub_nonneg.mp (by rw [eq]; exact Nat.cast_nonneg _)
  obtain ⟨f,g⟩ := s.loss_nonneg t crit nar le
  have prod : (r-reachLoss G F a b c q) *
      (cost F 4 a - (shore F a b c).card - serviceLoss G F a b c m) ≤ M := by
    rw [eq,serviceLoss_eq]
    exact s.idle_payment t crit nar le
  have e := rectangle_price (u := ((common3 F a b c).card : ℝ)) (Nat.cast_nonneg _)
    ha hb f g fit (show 0 ≤ M by unfold M; positivity) prod
  have pay := s.reach_estimate le (M := M) le_rfl
  simp only [losses,side,between,Side.gap,Side.targets,Side.demand]
  rw [holes_reverse F (shore F c a b),shore_swap F a c b]
  unfold r at e
  linarith only [e,mul_le_mul_of_nonneg_left pay (show 0 ≤ 4*A*B by positivity)]

end Erdos917.Accounts
