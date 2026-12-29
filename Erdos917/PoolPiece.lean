import Erdos917.PoolExtract

/-!
# A stable piece with high degree into a common pool
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {a b c x y : V}
    {A W X D U B I : Finset V} {α β d L R w t m T H p q : ℝ}

def PoolPiece (G F : SimpleGraph V) (D W : Finset V) (L p : ℝ) : Prop :=
  ∃ U ⊆ W, p ≤ U.card ∧ (∀ x ∈ U, ∀ y ∈ U, ¬G.Adj x y) ∧
    ∀ x ∈ U, (lackIn F D x:ℝ) < L

theorem PoolReserve.piece (res : PoolReserve F W α m w T)
    (crit : EdgeCritical G 5) (scr : Screened G F)
    (dis : Disjoint W D) (fit : (W.card:ℝ) ≤ α)
    (seen : ∀ z ∈ D, F.Adj b z) (floor : ∀ z ∈ D, d ≤ cost F 4 z)
    (rows : ∀ x ∈ W, F.Adj b x)
    (price : w ≤ 2*(Fintype.card V+2)-2*cost F 4 b-2*α-d)
    (budget : extraCost F W α-m*w ≤ H)
    (pt : 0 < t) (fee : 2*t ≤ T)
    (cap : H < (L-(α-W.card+m)-t)*T)
    (size : 2*L < D.card) (paid : extraCost F D d ≤ (D.card-2*L)*(w-2*t))
    (want : H ≤ ((W.card:ℝ)-2*m-p)*t) :
    PoolPiece G F D W L p := by
  obtain ⟨U,sub,low,few,cnt⟩ := res.extract dis fit budget pt.le fee cap
  exact ⟨U,sub,by linarith only [le_of_mul_le_mul_right (cnt.trans want) pt],
    pool_stable crit scr.toCoupled scr.le (fun x hx => rows x (sub hx))
      seen floor price low few size paid,few⟩

theorem PoolPiece.rank (l : PoolPiece G F D W L p) (r : PoolPiece G F D B R q)
    (crit : EdgeCritical G 5) (le : F ≤ G) (ab : F.Adj a b)
    (left : ∀ x ∈ W, x ≠ a ∧ ¬F.Adj a x ∧ F.Adj b x)
    (right : ∀ y ∈ B, y ≠ b ∧ ¬F.Adj b y ∧ F.Adj a y)
    (both : ∀ z ∈ D, F.Adj a z ∧ F.Adj b z)
    (order : R ≤ L) (fit : 2*L+R ≤ D.card) :
    max 0 (2*p-cost F 4 a)*max 0 (2*q-cost F 4 b) ≤ (holes F W B:ℝ) := by
  obtain ⟨U,us,up,ui,uf⟩ := l
  obtain ⟨I,is',ip,ii,if'⟩ := r
  have h := pool_of_degrees ab le (fun x hx => left x (us hx)) (fun y hy => right y (is' hy))
    both uf if' order fit
  have raw := (h.holes crit le (fun x hx => (left x (us hx)).2.1)
    (fun x hx => (right x (is' hx)).2.1) ui ii).trans (holes_mono le_rfl us is')
  have side (J : Finset V) (x) (z : ℝ) (sz : z ≤ J.card) :
      max 0 (2*z-cost F 4 x) ≤ ((2*J.card-lack F x:ℕ):ℝ) := by
    have cmp : 2*(J.card:ℝ) ≤ ((2*J.card-lack F x:ℕ):ℝ)+lack F x := by
      exact_mod_cast show 2*J.card ≤ 2*J.card-lack F x+lack F x by omega
    apply max_le (Nat.cast_nonneg _)
    unfold cost
    linarith only [cmp,sz]
  apply (mul_le_mul (side U a p up) (side I b q ip) (le_max_left _ _) (Nat.cast_nonneg _)).trans
  exact_mod_cast raw

end Erdos917
