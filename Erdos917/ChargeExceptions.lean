import Erdos917.ChargeChoice

/-!
# Accounting for all triangles whose three charges differ somewhere
-/

namespace Erdos917.Charge
open Finset SimpleGraph
open scoped Classical

noncomputable section

variable {V I : Type*} [Fintype V] {F : Network V I} {d : Rates} {i : I}
    {X Y U : Finset V} {x y z : V} {w g : V → ℝ} {a q τ : ℝ}

def Network.wild (F : Network V I) (x y : V) : Finset V :=
  univ.filter (F.mixed x y)

def Network.extra (F : Network V I) (w : V → ℝ) (x y : V) : ℝ :=
  w x * w y * ∑ z ∈ F.wild x y, w z

theorem extra_nonneg (hw : ∀ v, 0 ≤ w v) (F : Network V I) (x y : V) :
    0 ≤ F.extra w x y :=
  mul_nonneg (mul_nonneg (hw x) (hw y)) (sum_nonneg fun z _ => hw z)

theorem mixed_nonneg (F : Network V I) : 0 ≤ F.exceptions := by
  unfold Network.exceptions
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => by
    split <;> norm_num

theorem sum_extra (hw : ∀ v, 0 ≤ w v) (cap : ∀ v, w v ≤ q)
    (F : Network V I) (d : Rates) (X Y : Finset V) :
    ∑ x ∈ X, ∑ y ∈ F.near Y x, d.K*F.extra w x y ≤ d.K*q^3*F.exceptions := by
  have eq : F.exceptions = ∑ x, ∑ y, ∑ _ ∈ F.wild x y, (1:ℝ) := by
    simp only [Network.exceptions,Network.wild,sum_filter]
  have big (x y z) : w x*w y*w z ≤ q^3 := by
    have qp := (hw x).trans (cap x)
    rw [pow_succ,sq]
    exact mul_le_mul (mul_le_mul (cap x) (cap y) (hw y) qp) (cap z) (hw z)
      (mul_nonneg qp qp)
  have non (x y) := mul_nonneg d.top.le (extra_nonneg hw F x y)
  calc
    _ ≤ ∑ x ∈ X, ∑ y, d.K*F.extra w x y := by
      apply sum_le_sum
      intro x _
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun y _ _ => non x y)
    _ ≤ ∑ x, ∑ y, d.K*F.extra w x y :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ => sum_nonneg fun y _ => non x y
    _ ≤ _ := by
      rw [eq]
      simp only [Network.extra,mul_sum,mul_one]
      exact sum_le_sum fun x _ => sum_le_sum fun y _ => sum_le_sum fun z _ =>
        mul_le_mul_of_nonneg_left (big x y z) d.top.le

theorem count_first (hw : ∀ v, 0 ≤ w v) (hx : x ∈ F.part i)
    (hy : y ∈ F.near (F.part i) x) :
    ∑ z ∈ F.seeds x ∩ F.seeds y, w z ≤ ∑ z ∈ F.wild x y, w z := by
  apply sum_le_sum_of_subset_of_nonneg _ (fun z _ _ => hw z)
  exact fun z hz => mem_filter.mpr ⟨mem_univ z,first_mixed hx hy hz⟩

theorem count_second (hw : ∀ v, 0 ≤ w v) (hx : x ∈ F.part i)
    (hy : y ∈ F.near (F.away i) x) :
    ∑ z ∈ F.near (F.away i) x ∩ F.near (F.away i) y, w z ≤
      (∑ z ∈ F.seeds x ∩ F.inside y, w z)+∑ z ∈ F.wild x y, w z := by
  rw [← sum_union_inter]
  apply le_trans _ (le_add_of_nonneg_right (sum_nonneg (fun z _ => hw z)))
  apply sum_le_sum_of_subset_of_nonneg _ (fun z _ _ => hw z)
  intro z hz
  obtain ⟨a,b⟩ := mem_inter.mp hz
  rcases second_mixed hx (near_mem.mp hy).1 (near_mem.mp a).1 (near_mem.mp hy).2
      (near_mem.mp a).2 (near_mem.mp b).2 with h|h
  · exact mem_union_left _ h
  exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,h⟩)

end

end Erdos917.Charge
