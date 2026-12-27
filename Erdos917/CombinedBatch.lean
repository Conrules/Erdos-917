import Erdos917.AvoidMatch
import Erdos917.PrivateReserve

/-!
# Simultaneous charges for the internal and external matchings

Only the vertices of the selected batch are used in the charge on
the shore. The complementary matching can be charged in full.
-/

namespace Erdos917
open Finset SimpleGraph EdgeRows
open scoped Classical

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {a b c u : V}
    {A T X : Finset V} {p : V → V} {m i q : ℕ}

theorem PrivateBatch.reserved_on_targets (w : PrivateBatch G F u A T X p)
    (h : GreedyTriangle F a b c) (crit : EdgeCritical G 5) (scr : Screened G F)
    (low : totalCost F 4 < 0.3949*(Fintype.card V : ℝ)^2) (side : Chargeable F a b c u A) :
    X.card * (cost F 4 a + 0.2*(Fintype.card V+2) + (T.card : ℝ) - 2*cost F 4 u) +
      (X.card : ℝ)^2/4 ≤ exteriorFree F a b c + extraCost F X (cost F 4 u) := by
  have cap (x y : V) (e : G.Adj x y) :
      ((link F x y).card : ℝ)+cost F 4 a ≤ (1-0.2) * Fintype.card V := by
    rw [show (1 : ℝ)-0.2=0.8 by norm_num]
    exact scr.link_four_fifths e h.first low
  have bill := w.total_price scr.le crit scr.toCoupled cap (by norm_num)
  have out (x : V) (hx : x ∈ X.image p) :
      x ∉ fourParts F a b c ∧ cost F 4 x - cost F 4 u ≤ residualCost F a b c x := by
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact side.external _ (w.miss _ hy) (w.outside _ hy)
  have sep : Disjoint (fourParts F a b c) (X.image p) :=
    Finset.disjoint_left.mpr fun x hx hy => (out x hy).1 hx
  have second : extraCost F (X.image p) (cost F 4 u) ≤
      ∑ x ∈ X.image p, residualCost F a b c x :=
    sum_le_sum fun x hx => (out x hx).2
  rw [extraCost_eq] at second
  rw [extraCost_eq]
  rw [card_image_iff.mpr w.inj] at second
  linarith only [bill,second,h.exterior sep,h.first c]

theorem ShoreData.together {weight : ℝ} (s : ShoreData G F u A m i q) (h : GreedyTriangle F a b c)
    (crit : EdgeCritical G 5) (scr : Screened G F) (big : 60 ≤ (Fintype.card V : ℝ))
    (low : totalCost F 4 < 0.3949*(Fintype.card V : ℝ)^2) (side : Chargeable F a b c u A)
    (binary : ∃ g, BinaryOn G A g)
    (endpoint : ∀ x ∈ A, ∀ y ∈ A, G.Adj x y →
      weight ≤ (cost F 4 x - cost F 4 u) + (cost F 4 y - cost F 4 u)) :
    let t := (A.card : ℝ)-q
    let f := t-m
    f*(cost F 4 a + 0.2*(Fintype.card V+2)+t-2*cost F 4 u) + f^2/4 + m * weight ≤
      exteriorFree F a b c + extraCost F A (cost F 4 u) := by
  dsimp only
  obtain ⟨g,hg⟩ := binary
  have pos : m * weight ≤ extraCost F A (cost F 4 u) := by
    obtain ⟨I,hI,size,_⟩ := s.reports
    obtain ⟨j,hj⟩ := hI.matching hg
    exact hj.extra size side.inside endpoint
  have fit : (q : ℝ) + m ≤ A.card := by exact_mod_cast s.size
  by_cases large : 3 ≤ A.card
  · by_cases active : m < A.card-q
    · obtain ⟨I,hI,size⟩ := s.exactCover large
      obtain ⟨j,hj⟩ := hI.matching hg
      obtain ⟨T,v,e⟩ := s.realized large active
      obtain ⟨X,p,w,r,dis⟩ := v.avoid hj size
      have add := hj.remaining size (w.sub.trans v.sub) dis side.inside endpoint
      have qt : q ≤ A.card := by have := s.size; omega
      have bound := w.reserved_on_targets h crit scr low side
      have mt : m ≤ T.card := by omega
      rw [r,Nat.cast_sub mt,e,Nat.cast_sub qt] at bound
      linarith only [bound,add]
    have eq : (A.card : ℝ)-q-m = 0 := by
      have value : q + m = A.card := by have := s.size; omega
      have cast : (q : ℝ) + m = A.card := by exact_mod_cast value
      linarith only [cast]
    rw [eq]
    linarith only [h.exterior_nonneg,pos]
  have few : (A.card : ℝ) ≤ 2 := by exact_mod_cast (show A.card ≤ 2 by omega)
  have pay := small_reserve big (h.last_lower crit scr.toCoupled scr.le) (h.first c)
    (h.first u) (t := (A.card : ℝ)-q) (f := (A.card : ℝ)-q-m)
    (by linarith only [few,Nat.cast_nonneg (α := ℝ) q])
    (by linarith only [fit]) (sub_le_self _ (Nat.cast_nonneg _))
  linarith only [pay,h.exterior_floor,pos]

end Erdos917
