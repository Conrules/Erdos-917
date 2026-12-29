import Erdos917.FitCorner
import Erdos917.LinkThin

/-!
# Controlling pairs of links by counting four-step walks
-/

namespace Erdos917.TraceFit
open Avoiding (walks_bound walks_lower)
open Finset SimpleGraph EdgeRows Rooted
open scoped Classical

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {X Y : Finset V}
  {t : ℕ} {v : V} {δ p : ℝ}

def thin (G F : SimpleGraph V) (v : V) (t : ℕ) (w : ℝ) : SimpleGraph V where
  Adj a b := F.Adj a b ∧ Cheap G (link F v b) (link F v a) t w
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.flip⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

theorem thin_le (G F : SimpleGraph V) (v : V) (t : ℕ) (w : ℝ) :
    thin G F v t w ≤ F := fun _ _ h => h.1

theorem thin_cut (crit : EdgeCritical G 5) (le : F ≤ G)
    (xs : X ⊆ outNbr F v) (ys : Y ⊆ outNbr F v) (dis : Disjoint X Y)
    (pos : 0 < δ) (hp : 0 < p)
    (gap : 2*δ*Fintype.card V + 4*(t:ℝ)+2 < p^3*Fintype.card V) :
    Avoiding.count X Y (thin G F v t (δ^2*Fintype.card V)).Adj ≤ p*(Fintype.card V:ℝ)^2 := by
  let J := thin G F v t (δ^2*Fintype.card V)
  have sub : J ≤ F := thin_le _ _ _ _ _
  by_contra! many
  have high := walks_bound (G:=J) (fun _ ha _ hb ab =>
    corner crit le sub xs ys dis ha hb ab pos ab.2)
  have lo := walks_lower hp many.le
  have ep : 0 < Avoiding.count X Y J.Adj := lt_of_le_of_lt (by positivity) many
  let : Nonempty V := ⟨v⟩
  have np : 0 < (Fintype.card V:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have e := le_of_mul_le_mul_left (lo.trans high) ep
  linarith only [e,mul_lt_mul_of_pos_right gap np]

theorem thin_arcs (crit : EdgeCritical G 5) (le : F ≤ G)
    (pos : 0 < δ) (hp : 0 < p)
    (gap : 2*δ*Fintype.card V + 4*(t:ℝ)+2 < p^3*Fintype.card V) (v : V) :
    internalArcs (thin G F v t (δ^2*Fintype.card V)) (outNbr F v) ≤
      6*(p*(Fintype.card V:ℝ)^2) := by
  obtain ⟨c⟩ := crit.colorable
  apply Avoiding.colored_arcs (J:=thin G F v t (δ^2*Fintype.card V)) ⟨Coloring.mk c (fun h => c.valid (le h.1))⟩
  exact fun _ xs _ ys dis => thin_cut crit le xs ys dis pos hp gap

end Erdos917.TraceFit
