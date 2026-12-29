import Erdos917.FitSplit
import Erdos917.LinkRetain

/-!
# A rank and private selection test at a triangle
-/

namespace Erdos917.TraceFit
open Avoiding Finset SimpleGraph EdgeRows Rooted
open scoped Classical

variable {V : Type*} [Fintype V] {G F J : SimpleGraph V} {X Y : Finset V}
  {v a b : V} {t : ℕ} {δ : ℝ}

theorem corner (crit : EdgeCritical G 5) (le : F ≤ G) (sub : J ≤ F)
    (xs : X ⊆ outNbr F v) (ys : Y ⊆ outNbr F v) (dis : Disjoint X Y)
    (ha : a ∈ X) (hb : b ∈ Y) (ab : J.Adj a b) (pos : 0 < δ)
    (light : Cheap G (link F v b) (link F v a) t (δ^2*Fintype.card V)) :
    Avoiding.count (within J X b) (within J Y a) J.Adj ≤
      2*δ*(Fintype.card V:ℝ)^2+(4*t+2)*(Fintype.card V:ℝ) := by
  obtain ⟨m,k,r,s,⟨A,P,trim,bl,l,lc⟩,⟨D,Q,drop,br,u,uc⟩,fit,other⟩ := light
  let U := ((within J X b) ∩ A).erase a
  let W := ((within J Y a) ∩ D).erase b
  have left : within J X b ⊆ link F v b := fun x hx =>
    mem_link.mpr ⟨(mem_outNbr F).mp (xs (mem_within.mp hx).1),sub (mem_within.mp hx).2⟩
  have right : within J Y a ⊆ link F v a := fun y hy =>
    mem_link.mpr ⟨(mem_outNbr F).mp (ys (mem_within.mp hy).1),sub (mem_within.mp hy).2⟩
  have ux : U ⊆ within J X b := (erase_subset _ _).trans inter_subset_left
  have wy : W ⊆ within J Y a := (erase_subset _ _).trans inter_subset_left
  have ua : U ⊆ A := (erase_subset _ _).trans inter_subset_right
  have wd : W ⊆ D := (erase_subset _ _).trans inter_subset_right
  have xm : U ⊆ X := ux.trans (filter_subset _ _)
  have ym : W ⊆ Y := wy.trans (filter_subset _ _)
  have av := (le ((mem_outNbr F).mp (xs ha))).symm
  have bv := (le ((mem_outNbr F).mp (ys hb))).symm
  have vu : v ∉ U := fun hv => ((mem_outNbr F).mp (xs (xm hv))).ne rfl
  have vw : v ∉ W := fun hv => ((mem_outNbr F).mp (ys (ym hv))).ne rfl
  have out (t : V) (h : t = a ∨ t = b ∨ t = v) :
      t ∉ (U : Set V) ∧ t ∉ (W : Set V) := by
    rcases h with rfl | rfl | rfl
    · exact ⟨notMem_erase _ _,fun ht => disjoint_left.mp dis ha (ym ht)⟩
    · exact ⟨fun ht => disjoint_left.mp dis (xm ht) hb,notMem_erase _ _⟩
    exact ⟨vu,vw⟩
  have rows (x : V) (hx : x ∈ (U : Set V)) : G.Adj b x ∧ G.Adj v x :=
    ⟨le (mem_link.mp (left (ux hx))).2,le (mem_link.mp (left (ux hx))).1⟩
  have cols (y : V) (hy : y ∈ (W : Set V)) : G.Adj a y ∧ G.Adj v y :=
    ⟨le (mem_link.mp (right (wy hy))).2,le (mem_link.mp (right (wy hy))).1⟩
  have apart : Disjoint (U : Set V) W :=
    Set.disjoint_left.mpr fun _ h k => disjoint_left.mp dis (xm h) (ym k)
  have cover (x : V) (hx : x ∈ U) (y : V) (hy : y ∈ W) (adj : G.Adj x y) :
      ∃ p q, Cert G U W p q x y :=
    crit.anchorBridge (le (sub ab)) av bv apart out rows cols hx hy adj
  let : Nonempty V := ⟨v⟩
  have raw := TraceFit.rectangle Fintype.card_pos (bl.mono ua) (br.mono wd) (l.mono ua) (u.mono wd)
    (lc.mono ua) (uc.mono wd) pos fit other cover
  have loss := two_restrictions (sub.trans le) ux wy
    (inter_loss left trim.2 a) (inter_loss right drop.2 b)
  rw [Nat.cast_add,Nat.cast_one] at loss
  linarith only [raw,loss]

end Erdos917.TraceFit
