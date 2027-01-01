import Erdos917.VariationRestrict
import Erdos917.VariationConflict

/-!
# Many columns with triangles on three distinct rows
-/

namespace Erdos917.Variation
open Finset SimpleGraph
open scoped Classical

noncomputable section

open Charge Draw Real
open Selector (Spot row link copies flagged trim mem_link trim_sub weight)

variable {V I : Type*} [Fintype V] {A N : V → Finset V} {R : V → V → Finset V}
  {k L H q n s v m : ℝ} {x y z : V} {t : ℕ} {f : I → V} {W : Finset V}
  {sym : ∀ x z, R x z = R z x}

def crowded (N : V → Finset V) (R : V → V → Finset V) (L m k : ℝ) : Finset V :=
  univ.filter fun u => 10*L*Fintype.card V*k^2 <
    stage L m k (Fintype.card V)*genuine (trim N R L k) R u

theorem crowded_of_all (hL : 1 ≤ L) (hk : 1 ≤ k)
    (scale : (Fintype.card V:ℝ) ≤ k^2)
    (cap : stage L m k (Fintype.card V)*k ≤ (Fintype.card V:ℝ)) (u : V)
    (big : 16*L*Fintype.card V*k^2 <
      stage L m k (Fintype.card V)*trianglesAt (trim N R L k) R u) :
    u ∈ crowded N R L m k := by
  have p := stage_pos L m k (Fintype.card V)
  have lp := zero_lt_one.trans_le hL
  have d := mul_le_mul_of_nonneg_left (genuine_bound hL hk N R u) p.le
  have e := mul_le_mul_of_nonneg_left (cap.trans scale)
    (show 0 ≤ L*Fintype.card V by positivity)
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  linarith only [big,d,e]

theorem many_columns (hL : 1 ≤ L) (hk : 1 ≤ k) (hm : 0 ≤ m)
    (n : 0 < Fintype.card V) (scale : (Fintype.card V:ℝ) ≤ k^2)
    (cap : stage L m k (Fintype.card V)*k ≤ (Fintype.card V:ℝ))
    (sym : ∀ x z, R x z = R z x) (off : ∀ x, R x x = ∅)
    (size : ∀ x z, ((R x z).card:ℝ) ≤ k)
    (small : ∀ t : ℕ, 1 ≤ t → Capacity N R (Fin t) m)
    (dense : 3*(Fintype.card V:ℝ)^2 ≤ L*length N) :
    (Fintype.card V:ℝ) < L*(crowded N R L m k).card := by
  let B := crowded N R L m k
  have p := stage_pos L m k (Fintype.card V)
  by_contra! few
  have raw := discard_dense (B:=B) hL dense few
  obtain ⟨u,hit⟩ := conflict_column hL hk hm n scale cap sym off size
    (fun t ht => discard_capacity (small t ht) hm B) raw
  have large := hit.trans_le (mul_le_mul_of_nonneg_left
    (trianglesAt_mono (discard_sub N R B L k) u) p.le)
  have mem : u ∈ B := crowded_of_all hL hk scale cap u large
  rw [discard_zero mem,mul_zero] at hit
  have lp := zero_lt_one.trans_le hL
  exact (show 0 ≤ 16*L*Fintype.card V*k^2 by positivity).not_gt hit

end

end Erdos917.Variation
