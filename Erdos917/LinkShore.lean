import Erdos917.LinkAllowance

/-!
# Simultaneous internal, external and link charges
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {a b c u : V}
    {A T X : Finset V} {p : V → V} {g : ℝ} {m i q : ℕ}

theorem PrivateBatch.link_allowance (w : PrivateBatch G F u A T X p)
    (h : GreedyTriangle F a b c) (crit : EdgeCritical G 5) (scr : Screened G F)
    (side : Chargeable F a b c u A) (choice : g = cost F 4 u ∨ g = cost F 4 b)
    (pos : X.Nonempty) :
    LinkAllowance (Fintype.card V+2) (cost F 4 a) (cost F 4 u) g T.card X.card
      (totalCost F 4+2*cost F 4 c) (exteriorFree F a b c+extraCost F X (cost F 4 u)) := by
  intro k hk _
  obtain ⟨t,lower,joint⟩ := w.link_payment scr crit h.first side.inside pos
  apply joint_link_price lower _ (w.endpoint_budget h side choice) hk
  linarith only [joint,h.first c,Nat.cast_nonneg (α := ℝ) (Fintype.card V)]

theorem ShoreData.link_allowance {weight : ℝ} (s : ShoreData G F u A m i q)
    (h : GreedyTriangle F a b c) (crit : EdgeCritical G 5) (scr : Screened G F)
    (big : 2000000 ≤ (Fintype.card V : ℝ))
    (side : Chargeable F a b c u A) (choice : g = cost F 4 u ∨ g = cost F 4 b)
    (cap : g ≤ Fintype.card V+2) (binary : ∃ f, BinaryOn G A f)
    (endpoint : ∀ x ∈ A, ∀ y ∈ A, G.Adj x y →
      weight ≤ (cost F 4 x - cost F 4 u) + (cost F 4 y - cost F 4 u)) :
    LinkAllowance (Fintype.card V+2) (cost F 4 a) (cost F 4 u) g (A.card-q) (A.card-q-m)
      (totalCost F 4+2*cost F 4 c)
      (exteriorFree F a b c+extraCost F A (cost F 4 u)-m*weight) := by
  obtain ⟨_,col⟩ := binary
  have pos : m * weight ≤ extraCost F A (cost F 4 u) := by
    obtain ⟨I,hI,size,_⟩ := s.reports
    obtain ⟨j,hj⟩ := hI.matching col
    exact hj.extra size side.inside endpoint
  have money : 0 ≤ exteriorFree F a b c+extraCost F A (cost F 4 u)-m*weight :=
    sub_nonneg.mpr (le_add_of_nonneg_of_le h.exterior_nonneg pos)
  have floor : ((Fintype.card V : ℝ)+2)*cost F 4 a +
      ((A.card : ℝ)-q)*(cost F 4 u-cost F 4 a) ≤ totalCost F 4+2*cost F 4 c := by
    have pay := sum_le_sum (s := A) fun x hx => side.inside x hx
    rw [sum_const,nsmul_eq_mul] at pay
    linarith only [cost_split F A h.first,pay,h.first c,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) q) (sub_nonneg.mpr (h.first u))]
  have fit : (q : ℝ) + m ≤ A.card := by exact_mod_cast s.size
  by_cases large : 3 ≤ A.card
  · by_cases active : m < A.card-q
    · obtain ⟨I,hI,size⟩ := s.exactCover large
      obtain ⟨j,hj⟩ := hI.matching col
      obtain ⟨T,v,e⟩ := s.realized large active
      obtain ⟨X,p,w,r,dis⟩ := v.avoid hj size
      have add := hj.remaining size (w.sub.trans v.sub) dis side.inside endpoint
      have qt : q ≤ A.card := by have := s.size; omega
      have some : X.Nonempty := card_pos.mp (by omega)
      have bound := w.link_allowance h crit scr side choice some
      have mt : m ≤ T.card := by omega
      rw [r,Nat.cast_sub mt,e,Nat.cast_sub qt] at bound
      exact bound.mono (by linarith only [add])
    have eq : (A.card : ℝ)-q-m = 0 := by
      have value : q + m = A.card := by have := s.size; omega
      have cast : (q : ℝ) + m = A.card := by exact_mod_cast value
      linarith only [cast]
    rw [eq]
    exact LinkAllowance.empty floor money
  have few : (A.card : ℝ) ≤ 2 := by exact_mod_cast (show A.card ≤ 2 by omega)
  have first : 0 ≤ cost F 4 a := (cost_pos F (k := 4) (by norm_num) a).le
  have hg : 0 ≤ g := by rcases choice with rfl | rfl <;> exact first.trans (h.first _)
  exact LinkAllowance.small (by linarith only [big]) first (first.trans (h.first _)) hg cap
    floor money ((sub_le_self _ (Nat.cast_nonneg _)).trans few) (by linarith only [fit])
    (sub_le_self _ (Nat.cast_nonneg _))

end Erdos917