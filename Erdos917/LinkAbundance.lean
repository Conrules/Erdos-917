import Erdos917.LinkTotal

/-!
# Many ordered triangles resist the two-link test simultaneously at all three roots
-/

namespace Erdos917.Avoiding
open Finset SimpleGraph EdgeRows Rooted
open scoped Classical

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {t : ℕ} {ε δ p w : ℝ}

theorem survivor_cover (G F : SimpleGraph V) (t : ℕ) (w : ℝ) :
    triangleSum F (fun _ _ _ => 1) ≤
      triangleSum F (survivors G F t w) + 3*triangleSum F (penalty G F t w) := by
  let f := penalty G F t w
  have raw : triangleSum F (fun _ _ _ => 1) ≤
      triangleSum F (fun v a y => survivors G F t w v a y+f v a y+f a y v+f y v a) :=
    sum_le_sum fun v _ => sum_le_sum fun a _ => sum_le_sum fun y _ => account_triangle G F t w v a y
  have first := triangleSum_cycle F f
  have second := triangleSum_cycle F (fun v a y => f y v a)
  have rotate : triangleSum F (fun v a y => f a y v) = triangleSum F f :=
    (first.trans second).symm
  rw [triangleSum_add,triangleSum_add,triangleSum_add,rotate,← first] at raw
  unfold f at raw
  linarith only [raw]

theorem surviving_lower [DecidableRel F.Adj]
    (crit : EdgeCritical G 5) (le : F ≤ G)
    (pos : 0 < δ) (hp : 0 < p) (he : 0 < ε)
    (gap : 2*δ*Fintype.card V + 8*(t:ℝ)+2 < p^3*Fintype.card V)
    (dense : (1/4+ε)*(Fintype.card V:ℝ)^2 ≤ F.edgeFinset.card) :
    (2*ε-18*p)*(Fintype.card V:ℝ)^3 ≤
      triangleSum F (survivors G F t (δ^2*Fintype.card V)) := by
  let n := (Fintype.card V:ℝ)
  have ar : ((arcs F).card : ℝ) = 2*F.edgeFinset.card := by exact_mod_cast arcs_edges F
  have h : (1/2+2*ε)*n*Fintype.card V ≤ (arcs F).card := by
    unfold n
    linarith only [ar,dense]
  have h' := average_triangles (r:=(1/2+2*ε)*n) (by positivity) h
  have size : (1/2)*n*n ≤ (arcs F).card := by
    change _*n*n ≤ _ at h
    linarith only [h,mul_nonneg he.le (sq_nonneg n)]
  have b := mul_le_mul_of_nonneg_left size (show 0 ≤ 4*ε*n by positivity)
  unfold n at b h'
  linarith only [b,h',survivor_cover G F t (δ^2*Fintype.card V),
    penalty_total crit le pos hp gap]

theorem surviving_many [DecidableRel F.Adj] (crit : EdgeCritical G 5) (le : F ≤ G)
    (he : 0 < ε) (eq : δ = (ε/18)^3/12)
    (size : 1 < δ*Fintype.card V) (budget : (t:ℝ) ≤ δ*Fintype.card V)
    (dense : (1/4+ε)*(Fintype.card V:ℝ)^2 ≤ F.edgeFinset.card) :
    ε*(Fintype.card V:ℝ)^3 ≤ triangleSum F (survivors G F t (δ^2*Fintype.card V)) := by
  have pos : 0 < δ := by rw [eq]; positivity
  have gap : 2*δ*Fintype.card V + 8*(t:ℝ)+2 < (ε/18)^3*Fintype.card V := by
    linarith only [size,budget,congrArg (· * (Fintype.card V:ℝ)) eq]
  linarith only [surviving_lower crit le pos (by positivity) he gap dense]

theorem resistant_triangle (h : 0 < triangleSum F (survivors G F t w)) :
    ∃ v a b, F.Adj v a ∧ F.Adj a b ∧ F.Adj b v ∧ Resistant G F t w v a b := by
  unfold triangleSum at h
  obtain ⟨v,_,pv⟩ := some_pos h
  obtain ⟨a,ha,pa⟩ := some_pos pv
  obtain ⟨b,hb,pb⟩ := some_pos pa
  obtain ⟨vb,ab⟩ := mem_link.mp hb
  refine ⟨v,a,b,(mem_outNbr F).mp ha,ab,vb.symm,?_⟩
  by_contra bad
  rw [survivors,if_neg bad] at pb
  exact lt_irrefl _ pb

end Erdos917.Avoiding
