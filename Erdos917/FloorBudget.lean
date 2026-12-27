import Erdos917.TriangleFloor
import Erdos917.DisjointBound

/-!
# Common and individual expenses without greediness
-/

namespace Erdos917.Accounts
open SimpleGraph Finset EdgeRows
open scoped Classical

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {a b c : V} {p r : ℝ}

theorem floor_link (t : AnchorTriple F a b c) (scr : Screened G F)
    (low : totalCost F 4 < 0.3949*(Fintype.card V : ℝ)^2) (hp : ∀ z, p ≤ cost F 4 z) :
    ((common3 F a b c).card : ℝ) + (shore F a b c).card + p ≤
      0.8*((Fintype.card V : ℝ)+2) := by
  have dis : Disjoint (common3 F a b c) (shore F a b c) := by
    simp only [Finset.disjoint_left,mem_common3,mem_shore]
    tauto
  have sub : common3 F a b c ∪ shore F a b c ⊆ link F b c := by
    intro x hx
    rcases mem_union.mp hx with h | h
    · exact mem_link.mpr (mem_common3.mp h).2
    exact mem_link.mpr ((mem_shore F).mp h).2.2
  have count := card_le_card sub
  rw [card_union_of_disjoint dis] at count
  have bound : ((common3 F a b c).card : ℝ)+(shore F a b c).card ≤ (link F b c).card := by
    exact_mod_cast count
  linarith only [bound,scr.link_four_fifths (scr.le t.bc) hp low]

theorem floor_cap (t : AnchorTriple F a b c) (scr : Screened G F)
    (low : totalCost F 4 < 0.3949*(Fintype.card V : ℝ)^2)
    (eq : p = thresholdCost ((Fintype.card V : ℝ)+2) (cost F 4 a + cost F 4 b + cost F 4 c))
    (hp : ∀ z, p ≤ cost F 4 z) (A : Finset V) :
    extraCost F A p ≤ ((Fintype.card V : ℝ)+2)*(Fintype.card V+2) := by
  have first := floor_link t scr low (p := 0) fun z => (cost_pos F (by norm_num) z).le
  have bd : -0.52*((Fintype.card V : ℝ)+2) ≤ p := by
    unfold thresholdCost at eq
    linarith only [eq,first,t.shore_size,cost_pos F (k := 4) (by norm_num) a,
      Nat.cast_nonneg (α := ℝ) (overlap F b c),Nat.cast_nonneg (α := ℝ) (Fintype.card V)]
  have sub : extraCost F A p ≤ extraCost F univ p :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ => sub_nonneg.mpr (hp x)
  rw [extraCost_eq F univ,card_univ] at sub
  change extraCost F A p ≤ totalCost F 4 - Fintype.card V * p at sub
  have n := Nat.cast_nonneg (α := ℝ) (Fintype.card V)
  linarith only [sub,low,mul_le_mul_of_nonneg_left bd n,n,sq_nonneg (Fintype.card V : ℝ)]

theorem floor_total (F : SimpleGraph V) (a b c : V)
    (low : totalCost F 4 < 0.3949*(Fintype.card V : ℝ)^2)
    (hp : ∀ z, p ≤ cost F 4 z) (ha : 2*cost F 4 a ≤ (Fintype.card V : ℝ)+2)
    (price : ∀ z ∈ common3 F a b c, r ≤ cost F 4 z) :
    (common3 F a b c).card * (r-p) ≤
      0.3949*((Fintype.card V : ℝ)+2)^2 - (Fintype.card V+2)*p -
        (extraCost F (shore F a b c) p + extraCost F (shore F b c a) p +
          extraCost F (shore F c a b) p) := by
  have d₁ : Disjoint (shore F a b c) (shore F b a c) := by
    simp only [Finset.disjoint_left,mem_shore]
    tauto
  have d₂ : Disjoint (shore F a b c ∪ shore F b a c) (shore F c a b) := by
    simp only [Finset.disjoint_left,mem_union,mem_shore]
    tauto
  have d₃ : Disjoint (shore F a b c ∪ shore F b a c ∪ shore F c a b) (common3 F a b c) := by
    simp only [Finset.disjoint_left,mem_union,mem_shore,mem_common3]
    tauto
  have sub : extraCost F (fourParts F a b c) p ≤ extraCost F univ p :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ => sub_nonneg.mpr (hp x)
  rw [extraCost_eq F univ,card_univ] at sub
  change extraCost F (fourParts F a b c) p ≤ totalCost F 4 - Fintype.card V * p at sub
  have pay := reserve_cost (r := p) F price
  rw [shore_swap F b c a]
  unfold fourParts extraCost at sub
  rw [sum_union d₃,sum_union d₂,sum_union d₁] at sub
  unfold extraCost at pay ⊢
  have n3 : 3 ≤ Fintype.card V := by
    by_contra! h
    have n : (Fintype.card V : ℝ) < 3 := by exact_mod_cast h
    have b : (4 : ℝ) ≤ cost F 4 a := by unfold cost; norm_cast; omega
    linarith only [b,ha,n]
  have n : (3 : ℝ) ≤ Fintype.card V := by exact_mod_cast n3
  linarith only [sub,pay,low,hp a,ha,n]

end Erdos917.Accounts