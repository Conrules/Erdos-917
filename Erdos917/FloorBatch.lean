import Erdos917.FloorPool

/-!
# Joint payment of a cover and a disjoint private batch

No greedy order is needed. Vertices outside all four parts have
the same baseline price P in each of the three applications.
-/

namespace Erdos917
open Finset SimpleGraph EdgeRows Accounts
open scoped Classical

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {a b c u : V}
    {A T X : Finset V} {p : V → V} {m i q : ℕ} {P : ℝ}

theorem PrivateBatch.on_floor (w : PrivateBatch G F u A T X p)
    (crit : EdgeCritical G 5) (scr : Screened G F)
    (low : totalCost F 4 < 0.3949*(Fintype.card V : ℝ)^2)
    (hp : ∀ x, P ≤ cost F 4 x) (ha : 2*cost F 4 a ≤ 0.8*((Fintype.card V : ℝ)+2))
    (out : ∀ x, ¬F.Adj u x → x ∉ A → x ∉ fourParts F a b c) :
    X.card * (0.2*(Fintype.card V+2) + (T.card : ℝ) - cost F 4 u) +
      (X.card : ℝ)^2/4 ≤ floorPool F a b c P + extraCost F X (cost F 4 u) := by
  have cap (x y : V) (e : G.Adj x y) :
      ((link F x y).card : ℝ)+P ≤ (1-0.2) * Fintype.card V := by
    rw [show (1 : ℝ)-0.2=0.8 by norm_num]
    exact scr.link_four_fifths e hp low
  have bill := w.total_price scr.le crit scr.toCoupled cap (by norm_num)
  have sep : Disjoint (fourParts F a b c) (X.image p) := by
    apply Finset.disjoint_left.mpr
    intro z hz hz'
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz'
    exact out _ (w.miss _ hx) (w.outside _ hx) hz
  have budget := floor_pool_bound low hp ha sep
  rw [extraCost_eq,card_image_iff.mpr w.inj] at budget
  rw [extraCost_eq]
  linarith only [bill,budget,Nat.cast_nonneg (α := ℝ) (Fintype.card V)]

theorem ShoreData.floor_joint {weight : ℝ} (s : ShoreData G F u A m i q)
    (crit : EdgeCritical G 5) (scr : Screened G F)
    (low : totalCost F 4 < 0.3949*(Fintype.card V : ℝ)^2)
    (hp : ∀ x, P ≤ cost F 4 x) (ha : 2*cost F 4 a ≤ 0.8*((Fintype.card V : ℝ)+2))
    (out : ∀ x, ¬F.Adj u x → x ∉ A → x ∉ fourParts F a b c)
    (inside : ∀ x ∈ A, cost F 4 u ≤ cost F 4 x)
    (binary : ∃ g, BinaryOn G A g)
    (endpoint : ∀ x ∈ A, ∀ y ∈ A, G.Adj x y →
      weight ≤ (cost F 4 x - cost F 4 u) + (cost F 4 y - cost F 4 u)) :
    let t := (A.card : ℝ)-q
    let f := t-m
    f*(0.2*(Fintype.card V+2)+t-cost F 4 u) + f^2/4 + m * weight ≤
      floorPool F a b c P + extraCost F A (cost F 4 u) := by
  dsimp only
  obtain ⟨g,hg⟩ := binary
  have pos : m * weight ≤ extraCost F A (cost F 4 u) := by
    obtain ⟨I,hI,size,_⟩ := s.reports
    obtain ⟨j,hj⟩ := hI.matching hg
    exact hj.extra size inside endpoint
  have fit : (q : ℝ) + m ≤ A.card := by exact_mod_cast s.size
  by_cases large : 3 ≤ A.card
  · by_cases active : m < A.card-q
    · obtain ⟨I,hI,size⟩ := s.exactCover large
      obtain ⟨j,hj⟩ := hI.matching hg
      obtain ⟨T,v,e⟩ := s.realized large active
      obtain ⟨X,p,w,r,dis⟩ := v.avoid hj size
      have add := hj.remaining size (w.sub.trans v.sub) dis inside endpoint
      have qt : q ≤ A.card := by have := s.size; omega
      have bound := w.on_floor crit scr low hp ha out
      have mt : m ≤ T.card := by omega
      rw [r,Nat.cast_sub mt,e,Nat.cast_sub qt] at bound
      linarith only [bound,add]
    have eq : (A.card : ℝ)-q-m = 0 := by
      have value : q + m = A.card := by have := s.size; omega
      have cast : (q : ℝ) + m = A.card := by exact_mod_cast value
      linarith only [cast]
    rw [eq]
    linarith only [floor_pool_small low hp ha b c,pos,Nat.cast_nonneg (α := ℝ) (Fintype.card V)]
  have few : (A.card : ℝ) ≤ 2 := by exact_mod_cast (show A.card ≤ 2 by omega)
  let f := (A.card : ℝ)-q-m
  have left : 0 ≤ f := by unfold f; linarith only [fit]
  have right : f ≤ 2 := by
    unfold f
    linarith only [few,Nat.cast_nonneg (α := ℝ) m,Nat.cast_nonneg (α := ℝ) q]
  have cost4 : (4 : ℝ) ≤ cost F 4 u := by unfold cost; norm_cast; omega
  have cheap : (A.card : ℝ)-q-cost F 4 u+f/4 ≤ 0 := by
    linarith only [few,cost4,right,Nat.cast_nonneg (α := ℝ) q]
  have N : 0 ≤ (Fintype.card V : ℝ)+2 := by positivity
  have pay := mul_le_mul_of_nonneg_left cheap left
  have size := mul_le_mul_of_nonneg_right right N
  unfold f at pay size
  linarith only [pay,size,pos,N,floor_pool_small low hp ha b c]

end Erdos917