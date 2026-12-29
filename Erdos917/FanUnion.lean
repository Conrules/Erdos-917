import Erdos917.FanRank
import Erdos917.PoolReserve

/-!
# One payment for both maximum matchings and all common neighbors
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {a b c x y : V}
    {A B C D Q P W R I J : Finset V} {i j k : ℕ} {Z H T L M s t α β r w d u : ℝ}

variable {p : V → ℝ}

omit [Fintype V] in
theorem MaxStable.fan_cost (v : MaxStable G A I) (bin : ∃ f, BinaryOn G A f)
    (pos : ∀ x ∈ A, 0 ≤ p x)
    (charge : ∀ x ∈ A, ∀ y ∈ A, G.Adj x y → 1 ≤ p x+p y) :
    ((A \ I).card:ℝ) ≤ ∑ x ∈ A, p x := by
  obtain ⟨_,h⟩ := bin
  obtain ⟨f,mat⟩ := v.matching h
  have pay (x) (hx : x ∈ A \ I) : 0 ≤ pairSlack p f 1 x :=
    sub_nonneg.mpr (charge _ (mem_sdiff.mp hx).1 _ (v.sub (mat.mate x hx)) (mat.edge x hx))
  have amt := add_nonneg (sum_nonneg pay) (sum_nonneg (s:=I \ (A \ I).image f)
    fun x hx => pos x (v.sub (mem_sdiff.mp hx).1))
  rw [mat.slack_sum,mul_one] at amt
  exact sub_nonneg.mp amt

theorem fan_union (pos : ∀ x ∈ outNbr F b, 0 ≤ p x)
    (left : s ≤ ∑ x ∈ shore F a b c, p x)
    (right : t ≤ ∑ x ∈ shore F c b a, p x)
    (high : ∀ x ∈ common3 F a b c, 4 ≤ p x) :
    s+t+4*(common3 F a b c).card ≤ ∑ x ∈ outNbr F b, p x := by
  let A := shore F a b c
  let C := shore F c b a
  let D := common3 F a b c
  have dis : Disjoint A C := disjoint_left.mpr fun _ hx hy =>
    ((mem_shore F).mp hx).2.1 ((mem_shore F).mp hy).2.2.2
  have both : Disjoint (A ∪ C) D := by
    simp only [A,C,D,Finset.disjoint_left,mem_union,mem_shore,mem_common3]
    tauto
  have sub : A ∪ C ∪ D ⊆ outNbr F b := by
    simp only [A,C,D,subset_iff,mem_union,mem_shore,mem_common3,mem_outNbr]
    tauto
  have h := sum_le_sum high
  rw [sum_const,nsmul_eq_mul,mul_comm] at h
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg sub (fun x hx _ => pos x hx))
  rw [sum_union both,sum_union dis]
  exact add_le_add (add_le_add left right) h

theorem AnchorTriple.fan_pay (t : AnchorTriple F a b c) (crit : EdgeCritical G 5)
    (scr : Screened G F) (l : MaxStable G (shore F a b c) I)
    (r : MaxStable G (shore F c b a) J)
    (pos : ∀ x ∈ outNbr F b, 0 ≤ p x)
    (charge : ∀ x ∈ outNbr F b, ∀ y ∈ outNbr F b, G.Adj x y →
      (F.Adj a x ∧ F.Adj a y) ∨ (F.Adj c x ∧ F.Adj c y) → 1 ≤ p x+p y)
    (high : ∀ x ∈ common3 F a b c, 4 ≤ p x) :
    (((shore F a b c \ I).card):ℝ)+(shore F c b a \ J).card+4*(common3 F a b c).card ≤
      ∑ x ∈ outNbr F b, p x := by
  refine fan_union pos (l.fan_cost ((shore_anchors t.ab t.ac t.bc).binary crit scr.le scr.narrow)
    ?_ ?_) (r.fan_cost ((shore_anchors t.bc.symm t.ac.symm t.ab.symm).binary crit scr.le scr.narrow)
    ?_ ?_) high
  · exact fun x hx => pos x ((mem_outNbr F).mpr ((mem_shore F).mp hx).2.2.1)
  · intro x hx y hy xy
    obtain ⟨bx,cx⟩ := ((mem_shore F).mp hx).2.2
    obtain ⟨by',cy⟩ := ((mem_shore F).mp hy).2.2
    exact charge x ((mem_outNbr F).mpr bx) y ((mem_outNbr F).mpr by') xy (Or.inr ⟨cx,cy⟩)
  · exact fun x hx => pos x ((mem_outNbr F).mpr ((mem_shore F).mp hx).2.2.1)
  intro x hx y hy xy
  obtain ⟨bx,ax⟩ := ((mem_shore F).mp hx).2.2
  obtain ⟨by',ay⟩ := ((mem_shore F).mp hy).2.2
  exact charge x ((mem_outNbr F).mpr bx) y ((mem_outNbr F).mpr by') xy (Or.inl ⟨ax,ay⟩)

end Erdos917
