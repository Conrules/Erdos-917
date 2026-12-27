import Erdos917.LinkCorner
import Erdos917.OutsideColor

/-!
# An auxiliary graph on the neighbors of the root
-/

namespace Erdos917.Avoiding
open Finset SimpleGraph EdgeRows Rooted
open scoped Classical

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {X Y : Finset V}
  {t : ℕ} {v : V} {δ p : ℝ}

def thin (G F : SimpleGraph V) (v : V) (t : ℕ) (w : ℝ) : SimpleGraph V where
  Adj a b := F.Adj a b ∧ LightPair G (link F v b) (link F v a) t w
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.flip⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

theorem thin_le (G F : SimpleGraph V) (v : V) (t : ℕ) (w : ℝ) :
    thin G F v t w ≤ F := fun _ _ h => h.1

theorem thin_cut (crit : EdgeCritical G 5) (le : F ≤ G)
    (xs : X ⊆ outNbr F v) (ys : Y ⊆ outNbr F v) (dis : Disjoint X Y)
    (pos : 0 < δ) (hp : 0 < p)
    (gap : 2*δ*Fintype.card V + 8*(t:ℝ)+2 < p^3*Fintype.card V) :
    count X Y (thin G F v t (δ^2*Fintype.card V)).Adj ≤ p*(Fintype.card V:ℝ)^2 := by
  let J := thin G F v t (δ^2*Fintype.card V)
  have sub : J ≤ F := thin_le _ _ _ _ _
  by_contra! many
  have high := walks_bound (G:=J) (fun _ ha _ hb ab =>
    corner crit le sub xs ys dis ha hb ab pos ab.2)
  have lo := walks_lower hp many.le
  have ep : 0 < count X Y J.Adj := lt_of_le_of_lt (by positivity) many
  let : Nonempty V := ⟨v⟩
  have np : 0 < (Fintype.card V:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have e := le_of_mul_le_mul_left (lo.trans high) ep
  linarith only [e,mul_lt_mul_of_pos_right gap np]

omit [Fintype V] in
theorem colored_arcs {J : SimpleGraph V} {H : Finset V} {u : ℝ}
    (col : J.Colorable 6)
    (bound : ∀ X ⊆ H, ∀ Y ⊆ H, Disjoint X Y → count X Y J.Adj ≤ u) :
    internalArcs J H ≤ 6*u := by
  obtain ⟨c⟩ := col
  have one (i : Fin 6) (_ : i ∈ univ) :
      count (H.filter fun x => c x = i) H J.Adj ≤ u := by
    rw [color_cut c H i]
    exact bound _ (filter_subset _ _) _ sdiff_subset
      (disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp hy).2 hx)
  have all := sum_le_sum one
  rw [color_sum,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin] at all
  norm_num at all
  exact all

theorem thin_arcs (crit : EdgeCritical G 5) (le : F ≤ G)
    (pos : 0 < δ) (hp : 0 < p)
    (gap : 2*δ*Fintype.card V + 8*(t:ℝ)+2 < p^3*Fintype.card V) (v : V) :
    internalArcs (thin G F v t (δ^2*Fintype.card V)) (outNbr F v) ≤
      6*(p*(Fintype.card V:ℝ)^2) := by
  obtain ⟨c⟩ := crit.colorable
  apply colored_arcs (J:=thin G F v t (δ^2*Fintype.card V)) ⟨Coloring.mk c (fun h => c.valid (le h.1))⟩
  exact fun _ xs _ ys dis => thin_cut crit le xs ys dis pos hp gap

end Erdos917.Avoiding
