import Erdos917.ReuseCharge
import Erdos917.FitSplit
import Erdos917.LinkRetain

/-!
# Dense bridge rectangles after independent deletions in two links
-/

namespace Erdos917.Crossing
open TraceFit Avoiding Finset SimpleGraph EdgeRows Rooted
open scoped Classical

variable {V : Type*} [Fintype V] {G F J : SimpleGraph V} {X Y : Finset V}
  {v a b : V} {t : ℕ} {δ : ℝ}

/-- Every edge in the ambient graph is a bridge for some pair of witnesses.
We count only the edges of the potentially smaller graph F. -/
def Available (G : SimpleGraph V) (X Y : Finset V) : Prop :=
  ∀ x ∈ X, ∀ y ∈ Y, G.Adj x y → ∃ p q, Cert G X Y p q x y

omit [Fintype V] in
theorem Available.flip (h : Available G X Y) : Available G Y X := by
  intro y hy x hx yx
  obtain ⟨p,q,b⟩ := h x hx y hy yx.symm
  exact ⟨q,p,b.flip⟩

/-- After deleting at most t vertices on each side all available
subrectangles have small area in F. -/
def Small (G F : SimpleGraph V) (X Y : Finset V) (t : ℕ) (d : ℝ) : Prop :=
  ∃ A B, Trimmed X A t ∧ Trimmed Y B t ∧
    ∀ U ⊆ A, ∀ W ⊆ B, Disjoint U W → Available G U W →
      Avoiding.count U W F.Adj ≤ 2*d*(Fintype.card V:ℝ)^2

theorem Small.flip (h : Small G F X Y t δ) : Small G F Y X t δ := by
  obtain ⟨A,B,hA,hB,k⟩ := h
  refine ⟨B,A,hB,hA,?_⟩
  intro W hW U hU dis a
  rw [count_symm]
  exact k U hU W hW dis.symm a.flip

theorem find_rectangle {A B : Finset V} (h : ¬ Small G F X Y t δ)
    (l : Trimmed X A t) (r : Trimmed Y B t) :
    ∃ U ⊆ A, ∃ W ⊆ B, Disjoint U W ∧ Available G U W ∧
      2*δ*(Fintype.card V:ℝ)^2 < Avoiding.count U W F.Adj := by
  by_contra! none
  exact h ⟨A,B,l,r,none⟩

theorem corner (crit : EdgeCritical G 5) (le : F ≤ G) (sub : J ≤ F)
    (xs : X ⊆ outNbr F v) (ys : Y ⊆ outNbr F v) (dis : Disjoint X Y)
    (ha : a ∈ X) (hb : b ∈ Y) (ab : J.Adj a b)
    (light : Small G F (link F v b) (link F v a) t δ) :
    Avoiding.count (within J X b) (within J Y a) J.Adj ≤
      2*δ*(Fintype.card V:ℝ)^2+(2*t+2)*(Fintype.card V:ℝ) := by
  obtain ⟨A,D,trim,drop,light⟩ := light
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
  have raw := light U ua W wd (dis.mono xm ym) cover
  have loss := two_restrictions sub ux wy
    (inter_loss left trim.2 a) (inter_loss right drop.2 b)
  rw [Nat.cast_add,Nat.cast_one] at loss
  linarith only [raw,loss]

end Erdos917.Crossing
