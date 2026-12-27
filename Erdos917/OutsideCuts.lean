import Erdos917.OutsideColor

/-!
# Controlling every cut inside a neighborhood from two matching bounds
-/

namespace Erdos917.Avoiding
open Finset SimpleGraph EdgeRows Rooted
open scoped Classical

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {X Y H B : Finset V}
  {m k : ℕ} {v : V} {δ p : ℝ}

theorem cut_bound (crit : EdgeCritical G 5)
    (left : Profile G B X m k) (right : Profile G B Y m k)
    (pos : 0 < δ) (fit : (m:ℝ)*(1+k) ≤ δ^2*Fintype.card V)
    (sub : X ⊆ outNbr G v) (inc : Y ⊆ outNbr G v) (dis : Disjoint X Y)
    (hp : 0 < p)
    (gap : 2*δ*Fintype.card V + 3*(B.card:ℝ)+2 < p^3*Fintype.card V) :
    count X Y G.Adj ≤ p*(Fintype.card V:ℝ)^2 := by
  by_contra! many
  have high := walks_bound (fun _ ha _ hb ab =>
    anchored_rectangle crit left right pos fit sub inc dis ha hb ab)
  have lo := walks_lower hp many.le
  have ep : 0 < count X Y G.Adj := lt_of_le_of_lt (by positivity) many
  let : Nonempty V := ⟨v⟩
  have np : 0 < (Fintype.card V:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have e := le_of_mul_le_mul_left (lo.trans high) ep
  linarith only [e,mul_lt_mul_of_pos_right gap np]

theorem root_bound (crit : EdgeCritical G 5) (profile : Profile G B H m k)
    (pos : 0 < δ) (fit : (m:ℝ)*(1+k) ≤ δ^2*Fintype.card V)
    (sub : H ⊆ outNbr G v) (hp : 0 < p)
    (gap : 2*δ*Fintype.card V + 3*(B.card:ℝ)+2 < p^3*Fintype.card V) :
    internalArcs G H ≤ 6*(p*(Fintype.card V:ℝ)^2) := by
  apply internal_bound crit
  intro X sx Y sy dis
  exact cut_bound crit (profile.mono sx) (profile.mono sy) pos fit
    (sx.trans sub) (sy.trans sub) dis hp gap

end Erdos917.Avoiding
