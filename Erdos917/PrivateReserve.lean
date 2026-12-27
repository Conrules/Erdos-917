import Erdos917.ExteriorFree
import Erdos917.BatchPrice

/-!
# Paying a private matching without using the common-neighborhood budget

The amount outside the four parts pays the witnesses. The targets
use only the excess on their own shore. For shores of size at most
two, the finite shift covers the same numerical expression.
-/

namespace Erdos917
open Finset SimpleGraph EdgeRows
open scoped Classical

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {a b c u : V}
    {A T X : Finset V} {p : V → V} {m i q : ℕ}

structure Chargeable (F : SimpleGraph V) (a b c u : V) (A : Finset V) : Prop where
  inside : ∀ x ∈ A, cost F 4 u ≤ cost F 4 x
  external : ∀ x, ¬F.Adj u x → x ∉ A →
    x ∉ fourParts F a b c ∧ cost F 4 x - cost F 4 u ≤ residualCost F a b c x

theorem PrivateBatch.reserved (w : PrivateBatch G F u A T X p)
    (h : GreedyTriangle F a b c) (crit : EdgeCritical G 5) (scr : Screened G F)
    (low : totalCost F 4 < 0.3949*(Fintype.card V : ℝ)^2) (side : Chargeable F a b c u A) :
    X.card * (cost F 4 a + 0.2*(Fintype.card V+2) + (T.card : ℝ) - 2*cost F 4 u) +
      (X.card : ℝ)^2/4 ≤ exteriorFree F a b c + extraCost F A (cost F 4 u) := by
  have cap (x y : V) (e : G.Adj x y) :
      ((link F x y).card : ℝ)+cost F 4 a ≤ (1-0.2) * Fintype.card V := by
    rw [show (1 : ℝ)-0.2=0.8 by norm_num]
    exact scr.link_four_fifths e h.first low
  have bill := w.total_price scr.le crit scr.toCoupled cap (by norm_num)
  have first : extraCost F X (cost F 4 u) ≤ extraCost F A (cost F 4 u) :=
    sum_le_sum_of_subset_of_nonneg (w.sub.trans w.targets.sub)
      (fun x hx _ => sub_nonneg.mpr (side.inside _ hx))
  have out (x : V) (hx : x ∈ X.image p) :
      x ∉ fourParts F a b c ∧ cost F 4 x - cost F 4 u ≤ residualCost F a b c x := by
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact side.external _ (w.miss _ hy) (w.outside _ hy)
  have sep : Disjoint (fourParts F a b c) (X.image p) :=
    Finset.disjoint_left.mpr fun x hx hy => (out x hy).1 hx
  have second : extraCost F (X.image p) (cost F 4 u) ≤
      ∑ x ∈ X.image p, residualCost F a b c x :=
    sum_le_sum fun x hx => (out x hx).2
  rw [extraCost_eq] at first second
  rw [card_image_iff.mpr w.inj] at second
  linarith only [bill,first,second,h.exterior sep,h.first c]

theorem small_reserve {n d r s t f : ℝ} (big : 60 ≤ n) (hi : n ≤ 4*d)
    (first : r ≤ d) (minimum : r ≤ s) (few : t ≤ 2) (non : 0 ≤ f) (sub : f ≤ t) :
    f * (r+0.2*(n+2)+t-2*s) + f^2/4 ≤ 3*(d-r) := by
  have up : f ≤ 2 := sub.trans few
  rcases le_total (r+0.2*(n+2)+t-2*s+f/4) 0 with neg | pos
  · linarith only [mul_nonpos_of_nonneg_of_nonpos non neg,first]
  linarith only [mul_le_mul_of_nonneg_right up pos,up,big,hi,first,minimum,few]

theorem ShoreData.reserved (s : ShoreData G F u A m i q) (h : GreedyTriangle F a b c)
    (crit : EdgeCritical G 5) (scr : Screened G F) (big : 60 ≤ (Fintype.card V : ℝ))
    (low : totalCost F 4 < 0.3949*(Fintype.card V : ℝ)^2) (side : Chargeable F a b c u A) :
    let t := (A.card : ℝ)-q
    let f := t-m
    f*(cost F 4 a + 0.2*(Fintype.card V+2)+t-2*cost F 4 u) + f^2/4 ≤
      exteriorFree F a b c + extraCost F A (cost F 4 u) := by
  dsimp only
  have pos : 0 ≤ extraCost F A (cost F 4 u) :=
    sum_nonneg fun x hx => sub_nonneg.mpr (side.inside x hx)
  have fit : (q : ℝ) + m ≤ A.card := by exact_mod_cast s.size
  by_cases large : 3 ≤ A.card
  · by_cases active : m < A.card-q
    · obtain ⟨T,X,p,w,e,r⟩ := s.batch large active
      have qt : q ≤ A.card := by have := s.size; omega
      have bound := w.reserved h crit scr low side
      have mt : m ≤ T.card := by omega
      rw [r,Nat.cast_sub mt,e,Nat.cast_sub qt] at bound
      exact bound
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
