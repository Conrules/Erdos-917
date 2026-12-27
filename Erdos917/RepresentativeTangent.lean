import Erdos917.RepresentativePrice

/-!
# Quadratic form of the averaged bridge estimate
-/

namespace Erdos917.Representative
open SimpleGraph Finset Accounts
open scoped Classical

theorem tangent {B h M X t L : ℝ} (bh : B*X ≤ 2*h*M) (cap : X ≤ h^2)
    (hh : 0 ≤ h) (hm : 0 ≤ M) (ht : 0 ≤ t) (hl : 0 ≤ L) :
    0 ≤ 4*L*(2*M-t*X)+((t+L)*h-B)^2 := by
  by_cases ok : t*X ≤ 2*M
  · exact add_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr ok)) (sq_nonneg _)
  have xpos : 0 < X := by
    by_contra! bad
    exact ok ((mul_nonpos_of_nonneg_of_nonpos ht bad).trans (by positivity))
  have hp : 0 < h := lt_of_le_of_ne hh (by
    intro e
    rw [← e] at cap
    linarith)
  have neg : 0 ≤ t*h-B := by
    apply nonneg_of_mul_nonneg_left _ xpos
    linarith only [bh,mul_le_mul_of_nonneg_left (le_of_not_ge ok) hh]
  have aux : t*X-2*M ≤ (t*h-B)*h := by
    apply le_of_mul_le_mul_left _ hp
    linarith only [bh,mul_le_mul_of_nonneg_left cap neg]
  linarith only [mul_le_mul_of_nonneg_left aux hl, sq_nonneg ((t-L)*h-B)]

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {a b c : V}
    {m i q k j r : ℕ} {t L : ℝ}

theorem quadratic (s : ShoreData G F a (shore F a b c) m i q)
    (v : ShoreData G F b (shore F b a c) k j r)
    (an : AnchorTriple F a b c) (crit : EdgeCritical G 5) (le : F ≤ G)
    (ht : 0 ≤ t) (hl : 0 ≤ L) :
    let h := ((shore F a b c).card : ℝ)-m
    let B := (j : ℝ)-k
    let N := (side F a b c m i q).available (losses G F a b c m q)
      (common3 F a b c).card (between F a b c) (between F c a b)
    0 ≤ 4*L*(2*between F a b c-t*(h*(h-m)-N))+((t+L)*h-B)^2 := by
  intro h B N
  have m0 : m ≤ (shore F a b c).card := (Nat.le_add_left m q).trans s.size
  have h0 : 0 ≤ h := sub_nonneg.mpr (Nat.cast_le.mpr m0)
  have n0 : 0 ≤ N := le_trans (by positivity) (available_slack s le)
  refine tangent (price s v an crit le) ?_ h0 (Nat.cast_nonneg _) ht hl
  linarith only [n0,mul_nonneg h0 (Nat.cast_nonneg (α := ℝ) m)]

end Erdos917.Representative