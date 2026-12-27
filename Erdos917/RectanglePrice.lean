import Erdos917.ContactLoss

/-!
# Charging both losses of the exterior rectangle

Choose arbitrary nonnegative prices A and B. An exterior count M
dominates the rectangle (r-f)(p-g). The two losses f,g need not be
independent. Depending on the size of r-f and on p, the adjusted
cost dominates one of rp, (Au)r and (Bu)p. One square yields a
single lower bound valid in all three cases.
-/

namespace Erdos917

theorem rectangle_price {u r p f g M A B : ℝ} (hu : 0 ≤ u)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hf : 0 ≤ f) (hg : 0 ≤ g)
    (fit : f ≤ r) (zero : 0 ≤ M) (prod : (r-f)*(p-g) ≤ M) :
    0 ≤ 4*A*B*(M + A*(u*f) + B*(u*g) - r*p) + (A*r+B*p-A*B*u)^2 := by
  have wab : 0 ≤ 4*A*B := by positivity
  have one : 0 ≤ A*u*f := by positivity
  rcases le_total (B*u) (r-f) with more | less
  · have pay : B*u*p ≤ M + A*(u*f) + B*(u*g) := by
      rcases le_total g p with small | big
      · linarith only [one,prod,mul_le_mul_of_nonneg_right more (sub_nonneg.mpr small)]
      linarith only [one,zero,mul_le_mul_of_nonneg_left big (mul_nonneg hb hu)]
    linarith only [mul_le_mul_of_nonneg_left pay wab,sq_nonneg (A*r-B*p-A*B*u)]
  have foot : (r-f)*p ≤ M+B*(u*g) := by
    linarith only [prod,mul_le_mul_of_nonneg_right less hg]
  rcases le_total (A*u) p with big | small
  · have pay : A*u*r ≤ M + A*(u*f) + B*(u*g) := by
      linarith only [foot,mul_le_mul_of_nonneg_left big (sub_nonneg.mpr fit)]
    linarith only [mul_le_mul_of_nonneg_left pay wab,sq_nonneg (A*r-B*p+A*B*u)]
  have pay : r*p ≤ M + A*(u*f) + B*(u*g) := by
    linarith only [foot,mul_le_mul_of_nonneg_right small hf]
  exact add_nonneg (mul_nonneg wab (sub_nonneg.mpr pay)) (sq_nonneg _)

open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {a b c : V}
    {m i q : ℕ}

/-- Missing pairs between a shore and the common set, with the
shortfall of the reached set retained explicitly. -/
theorem touch_deficit (G F : SimpleGraph V) (le : F ≤ G) (a b c : V) (q : ℕ) :
    ((common3 F a b c).card : ℝ) * (q+reachLoss G F a b c q) ≤
      holes F (shore F a b c) (common3 F a b c) := by
  let Y := shore F a b c
  let U := common3 F a b c
  let T := reached G F a b c
  have inc : T ⊆ Y := inter_subset_left
  have eq : holes F (Y \ T) U = (Y \ T).card * U.card := by
    apply holes_full
    intro x hx z hz xz
    exact (mem_sdiff.mp hx).2 (mem_inter.mpr ⟨(mem_sdiff.mp hx).1,
      mem_contact.mpr ⟨z,hz,le xz⟩⟩)
  have cnt : ((Y \ T).card : ℝ)*U.card ≤ holes F Y U := by
    exact_mod_cast eq.symm.le.trans (holes_mono (F := F) le_rfl sdiff_subset (Subset.refl U))
  rw [card_sdiff_of_subset inc,Nat.cast_sub (card_le_card inc)] at cnt
  unfold reachLoss
  unfold T Y U at cnt
  linarith only [cnt]

theorem ShoreData.reach_estimate (_s : ShoreData G F a (shore F a b c) m i q)
    (le : F ≤ G) {M : ℝ} (payment : M ≤ holes F (shore F a b c) (exterior F a b c) +
      2*((shore F a b c).card : ℝ)) :
    (holes F (shore F a b c) (shore F b a c) : ℝ) +
      holes F (shore F a b c) (shore F c a b) +
      (common3 F a b c).card * (q+reachLoss G F a b c q) +
      M - (shore F a b c).card * (cost F 4 a - (shore F a b c).card) ≤
    extraCost F (shore F a b c) (cost F 4 a) + shoreArcs F (shore F a b c) := by
  have slack := arcs_slack F (shore F a b c)
  rw [internalArcs] at slack
  rw [extraCost_eq]
  linarith only [payment,touch_deficit G F le a b c q,slack,shore_extended F a b c]

end Erdos917
