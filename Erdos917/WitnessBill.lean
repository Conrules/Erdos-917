import Erdos917.WitnessPool

/-!
# Summing the common-neighbor test on a private matching
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {a b c x y : V}
    {A T X D P : Finset V} {p : V → V} {α β d k t h L H r : ℝ}

theorem PrivateBatch.common_bill (s : PrivateBatch G F a A T X p)
    (crit : EdgeCritical G 5) (pair : Coupled G F) (le : F ≤ G)
    (targets : ∀ x ∈ X, F.Adj b x) (images : ∀ x ∈ X, F.Adj b (p x))
    (seen : ∀ z ∈ D, F.Adj b z) (floor : ∀ z ∈ D, d ≤ cost F 4 z)
    (price : r ≤ 2*(Fintype.card V+2)-2*cost F 4 b-α-β-d)
    (low : ∀ x ∈ X, α ≤ cost F 4 x) (other : ∀ x ∈ X, β ≤ cost F 4 (p x))
    (hk : 0 ≤ k) (ht : 0 ≤ t) :
    2*t*X.card*(D.card+k*r) ≤
      t^2*((D.card-k*r)^2+4*k*extraCost F D d)+(X.card:ℝ)^2+
        4*t*(holes F X D+(holes F (X.image p) D:ℝ)+
          k*(extraCost F X α+extraCost F (X.image p) β)) := by
  let e x := cost F 4 x-α+(cost F 4 (p x)-β)
  let f x := (lackIn F D x:ℝ)+lackIn F D (p x)+k*e x
  have full : (∑ x ∈ X, f x) =
      (holes F X D:ℝ)+holes F (X.image p) D+k*(extraCost F X α+extraCost F (X.image p) β) := by
    unfold f e holes extraCost
    rw [sum_image s.inj,sum_image s.inj,Nat.cast_sum,Nat.cast_sum,
      sum_add_distrib,sum_add_distrib,← mul_sum,sum_add_distrib]
  rw [← full]
  rcases X.eq_empty_or_nonempty with hx|hx
  · rw [hx,card_empty,Nat.cast_zero,sum_empty]
    have pos : 0 ≤ extraCost F D d := sum_nonneg fun z hz => sub_nonneg.mpr (floor z hz)
    rw [mul_zero,zero_mul]
    positivity
  obtain ⟨x,hx,hmin⟩ := exists_min_image X f hx
  have cnt := sum_le_sum hmin
  rw [sum_const,nsmul_eq_mul] at cnt
  have pay := common_tangent crit pair le (targets x hx) (images x hx) (s.edge x hx) seen
    floor price (low x hx) (other x hx) hk ht (Nat.cast_nonneg X.card)
  dsimp only [f,e] at cnt ⊢
  linarith only [pay,mul_le_mul_of_nonneg_left cnt (show 0 ≤ 4*t by positivity)]

theorem PrivateBatch.third_class (s : PrivateBatch G F a A T X p)
    (crit : EdgeCritical G 5) (pair : Coupled G F) (le : F ≤ G)
    (targets : ∀ x ∈ X, F.Adj b x) (images : ∀ x ∈ X, F.Adj b (p x))
    (seen : ∀ z ∈ D, F.Adj b z) (floor : ∀ z ∈ D, d ≤ cost F 4 z)
    (price : r ≤ 2*(Fintype.card V+2)-2*cost F 4 b-α-β-d)
    (low : ∀ x ∈ X, α ≤ cost F 4 x) (other : ∀ x ∈ X, β ≤ cost F 4 (p x))
    (sep : Disjoint D A) (away : Disjoint D (X.image p))
    (left : extraCost F X α ≤ L) (right : extraCost F (X.image p) β ≤ H)
    (hk : 0 ≤ k) (ht : 0 ≤ t) :
    2*t*X.card*(D.card+k*r) ≤
      t^2*((D.card-k*r)^2+4*k*extraCost F D d)+(X.card:ℝ)^2+
        4*t*(holes F A D+H+X.card*(β-T.card)-(X.card:ℝ)^2/3+k*(L+H)) := by
  have bill := s.common_bill crit pair le targets images seen floor price low other hk ht
  have cap := s.image_deficit crit pair le images sep away right
  have sub : (holes F X D:ℝ) ≤ holes F A D :=
    Nat.cast_le.mpr (holes_mono le_rfl (s.sub.trans s.targets.sub) (Subset.refl D))
  apply bill.trans
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply add_le_add _ (mul_le_mul_of_nonneg_left (add_le_add left right) hk)
  linarith only [cap,sub]

end Erdos917
