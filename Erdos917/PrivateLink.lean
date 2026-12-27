import Erdos917.BatchPrice

/-!
# Keeping the cost of the private batch out of a link

The common neighborhood of a private edge in the original graph
is disjoint from every target and every chosen witness. Thus the
deficit estimate for the link can be spent without losing the cost
of any vertex in the two sets.
-/

namespace Erdos917
open Finset SimpleGraph EdgeRows
open scoped Classical

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {x y a : V}
    {A T X B : Finset V} {p : V → V} {b d : ℝ}

theorem Screened.link_with_reserve (s : Screened G F) (e : G.Adj x y)
    (minimum : ∀ z, b ≤ cost F 4 z) (sep : Disjoint B (link G x y)) :
    ∃ t : ℝ, (link F x y).card ≤ t ∧
      t^2 - b*t + Fintype.card V*b + extraCost F B b ≤
        totalCost F 4 + 0.0001*(Fintype.card V : ℝ)^2 := by
  rw [extraCost_eq]
  rcases (link F x y).eq_empty_or_nonempty with emp | hit
  · refine ⟨0,by rw [emp,card_empty,Nat.cast_zero],?_⟩
    linarith only [cost_split F B minimum,sq_nonneg (Fintype.card V : ℝ)]
  have sub : link F x y ⊆ link G x y := by
    intro z hz
    obtain ⟨u,v⟩ := mem_link.mp hz
    exact mem_link.mpr ⟨s.le u,s.le v⟩
  refine ⟨(link G x y).card,Nat.cast_le.mpr (card_le_card sub),?_⟩
  have deficit := s.safe x y e hit
  unfold Deficit at deficit
  push_cast at deficit
  have cmp : ∑ w ∈ link G x y, cost G 4 w ≤ ∑ w ∈ link G x y, cost F 4 w := by
    apply sum_le_sum
    intro w _
    exact add_le_add_left (Nat.cast_le.mpr (lack_antitone s.le w)) _
  have sum := cost_split F (B ∪ link G x y) minimum
  rw [sum_union sep,card_union_of_disjoint sep,Nat.cast_add] at sum
  linarith only [not_lt.mp deficit,cmp,sum]

namespace PrivateBatch

theorem away (w : PrivateBatch G F a A T X p) (hx : x ∈ X) :
    Disjoint (T ∪ X.image p) (link G x (p x)) := by
  refine Finset.disjoint_left.mpr ?_
  intro z hz hc
  obtain ⟨xz,pz⟩ := mem_link.mp hc
  rcases mem_union.mp hz with h | h
  · exact w.targets.ind _ (w.sub hx) _ h xz
  obtain ⟨y,hy,rfl⟩ := mem_image.mp h
  have eq := w.only _ hy _ (w.sub hx) xz
  exact pz.ne (congrArg p eq)

theorem capped_total (w : PrivateBatch G F a A T X p) (le : F ≤ G)
    (crit : EdgeCritical G 5) (pair : Coupled G F)
    (cap : ∀ x ∈ X, ((link F x (p x)).card : ℝ) ≤ d) :
    X.card * ((Fintype.card V+2 : ℝ) + T.card - d) + (X.card : ℝ)^2/4 ≤
      (∑ z ∈ X, cost F 4 z) + ∑ z ∈ X.image p, cost F 4 z := by
  have raw := sum_le_sum (s := X) fun x hx =>
    w.edge_price (d := -d) (r := 1) le hx (by linarith only [cap x hx]) le_rfl
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,sum_add_distrib] at raw
  rw [← Nat.cast_sum,← sum_image w.inj,← sum_image w.inj] at raw
  have low := pair.sparse_four crit le (X.image p)
  unfold SparseLevel at low
  rw [card_image_iff.mpr w.inj] at low
  push_cast at low
  unfold holes at low
  linarith only [raw,low]

theorem on_targets (w : PrivateBatch G F a A T X p)
    (inside : ∀ x ∈ A, d ≤ cost F 4 x) :
    (∑ z ∈ X, cost F 4 z) + (∑ z ∈ X.image p, cost F 4 z) +
      ((T.card : ℝ)-X.card)*d - ((T.card : ℝ)+X.card)*b ≤ extraCost F (T ∪ X.image p) b := by
  have sep := w.sep.mono w.targets.sub (Subset.refl (X.image p))
  have pay := sum_le_sum (s := T \ X) fun y hy => inside y (w.targets.sub (mem_sdiff.mp hy).1)
  rw [sum_const,nsmul_eq_mul,card_sdiff_of_subset w.sub,Nat.cast_sub (card_le_card w.sub)] at pay
  have eq := sum_sdiff w.sub (f := cost F 4)
  rw [extraCost_eq,sum_union sep,card_union_of_disjoint sep,card_image_iff.mpr w.inj,Nat.cast_add]
  linarith only [eq,pay]

end PrivateBatch
end Erdos917